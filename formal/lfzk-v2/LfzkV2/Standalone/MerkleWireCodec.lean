import LfzkV2.Current.MerkleWireCodec
import LfzkV2.Standalone.BodyScalars
import LfzkV2.Joint.Single.Basic
import Merkle.Indexed.Codec
import Merkle.Indexed.Independence

/-! Concrete preimages of the standalone SHA-256 column tree
(`Current.MerkleWireCodec` for one participant): the Rust joint tree with a
single participant, whose leaf appends that participant's opened column. The 32-byte
domain after each role label is a fixed public parameter; the deployed format
uses the protocol constant `hashDomain`. Leaf and node inputs use the raw
concatenations in `rust/src/runtime/v2/merkle/hash.rs`; transcript-operation
tags are not part of these hash inputs. Executable role inverses are constructed from the
canonical scalar representations, rather than supplied as assumptions. -/
noncomputable section
namespace LfzkV2.Standalone.MerkleWireCodec
open LfzkV2.Current
open Current.MerkleWireCodec (Salt leafDomain nodeDomain leafDomain_length nodeDomain_length domains_ne
  hashDomain participantLeafEquiv node nodeChildren)
open Merkle Merkle.Indexed
open TranscriptV2.Framing (FieldCodec encodeLE)
open scoped Classical

variable {k s n t : ℕ}
variable (P : Joint.Participant k s n t)

def physicalLeafEquiv : (Fin (P.backend.nw+3) → P.Carrier) ≃ (Joint.Single.family P).Leaf :=
  (participantLeafEquiv P).trans (Joint.Single.leafEquiv P).symm

variable {F' : Type}
variable (repr : Standalone.ProofBodyCodec.Representations F')
variable (binary : F' ≃ P.Carrier)
variable (context : Digest) (columnsFit : n ≤ 2^64)

def physical : PrefixCodec (Fin (P.backend.nw+3) → P.Carrier) :=
  PrefixCodec.vector ((PrefixCodec.field repr.binary).equiv binary) (P.backend.nw+3)

def leaf : PrefixCodec (Salt n × (Joint.Single.family P).Leaf) :=
  (((PrefixCodec.unsigned 8 n (by simpa only [show 256^8 = 2^64 by decide] using columnsFit)).pair
    ProofBodyCodec.nonce).pair ((physical P repr binary).equiv (physicalLeafEquiv P))).prefixed
      (leafDomain ++ List.ofFn context)

def codec : Codec (Salt n) (Joint.Single.family P).Leaf Digest Bytes where
  leafEnc := (leaf P repr binary context columnsFit).encode
  nodeEnc index := (node context index).encode

/-- A recognized input consumes its entire byte string. Context, column
index and nonce are retained in the same-role leaf preimage. -/
def decoders : RoleDecoders (codec P repr binary context columnsFit) where
  leafDec := CanonicalPrefix.readWhole (leaf P repr binary context columnsFit)
  nodeDec index := CanonicalPrefix.readWhole (node context index)
  leaf_roundTrip := CanonicalPrefix.readWhole_encode _
  node_roundTrip index := CanonicalPrefix.readWhole_encode (node context index)
  leaf_sound bytes value h := (CanonicalPrefix.readWhole_canonical _ bytes value h).symm
  node_sound index bytes value h := (CanonicalPrefix.readWhole_canonical (node context index) bytes value h).symm

theorem codec_inj : (codec P repr binary context columnsFit).Inj :=
  (decoders P repr binary context columnsFit).inj

/-- The public heap coordinate is included in the salted leaf input. The
wire opening itself still stores only its existing 32-byte nonce. -/
def bindSalt {Key : Type} (_key : Key) (column : Fin n) (nonce : MerkleNonce) : Salt n := (column,nonce)

theorem leaf_encode (value : Salt n × (Joint.Single.family P).Leaf) :
    (codec P repr binary context columnsFit).leafEnc value =
      leafDomain ++ List.ofFn context ++ encodeLE 8 value.1.1.val ++ List.ofFn value.1.2 ++
        (physical P repr binary).encode ((physicalLeafEquiv P).symm value.2) := by
  simp only [codec,leaf,PrefixCodec.prefixed,PrefixCodec.equiv,PrefixCodec.pair,PrefixCodec.marker,
    PrefixCodec.unsigned,Equiv.coe_fn_symm_mk,ProofBodyCodec.nonce,PrefixCodec.bytes_encode,List.append_assoc]

theorem node_encode (index : ℕ) (value : Digest × Digest) :
    (codec P repr binary context columnsFit).nodeEnc index value =
      nodeDomain ++ List.ofFn context ++ encodeLE 8 index ++ List.ofFn value.1 ++ List.ofFn value.2 := by
  simp only [codec,node,PrefixCodec.prefixed,PrefixCodec.equiv,PrefixCodec.pair,PrefixCodec.marker,
    Equiv.coe_fn_symm_mk,ProofBodyCodec.digest,PrefixCodec.bytes_encode,List.append_assoc]

theorem nodeChildren_encode (index : ℕ) (value : Digest × Digest) :
    nodeChildren ((codec P repr binary context columnsFit).nodeEnc index value) = some value := by
  unfold nodeChildren
  rw [if_pos (by rw [node_encode]; rfl)]
  let headerBytes := nodeDomain ++ List.ofFn context ++ encodeLE 8 index
  have length : headerBytes.length = nodeDomain.length + 32 + 8 := by
    simp only [headerBytes,List.length_append,List.length_ofFn,
      TranscriptV2.Framing.encodeLE_length]
  change CanonicalPrefix.readWhole (ProofBodyCodec.digest.pair ProofBodyCodec.digest)
    (((node context index).encode value).drop (nodeDomain.length + 32 + 8)) = some value
  change CanonicalPrefix.readWhole (ProofBodyCodec.digest.pair ProofBodyCodec.digest)
    ((headerBytes ++ (ProofBodyCodec.digest.pair ProofBodyCodec.digest).encode value).drop
      (nodeDomain.length + 32 + 8)) = some value
  rw [← length,List.drop_left]
  exact CanonicalPrefix.readWhole_encode _ value

/-- Supplying the heap index to the real decoder does not introduce more
than the same two child labels in the query-budget calculation. -/
theorem nodeChildren_of_decoded (index : ℕ) (raw : Bytes) (value : Digest × Digest)
    (decoded : (decoders P repr binary context columnsFit).nodeDec index raw = some value) :
    nodeChildren raw = some value := by
  rw [← (decoders P repr binary context columnsFit).node_sound index raw value decoded]
  exact nodeChildren_encode P repr binary context columnsFit index value

/-- Different live heap positions have different inputs even when all their
child digests coincide. The bound is the checked u64 wire-index range. -/
theorem node_positions_ne (first second : ℕ)
    (firstFits : first < 2^64) (secondFits : second < 2^64) (different : first ≠ second)
    (left right : Digest × Digest) :
    (codec P repr binary context columnsFit).nodeEnc first left ≠
      (codec P repr binary context columnsFit).nodeEnc second right := by
  intro same
  rw [node_encode,node_encode] at same
  simp only [List.append_assoc] at same
  have suffix := List.append_cancel_left (List.append_cancel_left same)
  have parsed := congrArg (TranscriptV2.Framing.readLE 8) suffix
  rw [TranscriptV2.Framing.readLE_encode_append 8 first _ (by
    simpa only [show 256^8 = 2^64 by decide] using firstFits),
    TranscriptV2.Framing.readLE_encode_append 8 second _ (by
    simpa only [show 256^8 = 2^64 by decide] using secondFits)] at parsed
  exact different (congrArg Prod.fst (Option.some.inj parsed))

/-- The two literal domains differ before any context bytes are read. -/
theorem role_ranges_disjoint (index : ℕ) (sm : Salt n × (Joint.Single.family P).Leaf) (dd : Digest × Digest) :
    (codec P repr binary context columnsFit).leafEnc sm ≠
      (codec P repr binary context columnsFit).nodeEnc index dd := by
  intro h
  have hp := congrArg (List.take 22) h
  rw [leaf_encode,node_encode] at hp
  have hl (tail : Bytes) : List.take 22 (leafDomain ++ tail) = leafDomain := by
    rw [← leafDomain_length]
    simp only [List.take_left]
  have hn (tail : Bytes) : List.take 22 (nodeDomain ++ tail) = nodeDomain := by
    rw [← nodeDomain_length]
    simp only [List.take_left]
  simp only [List.append_assoc,hl,hn] at hp
  exact domains_ne hp

/-- The independence proof uses exactly the tags and heap indices present
in Rust's hash preimages. No assumption that SHA outputs are distinct enters. -/
theorem separated : Merkle.Indexed.Separated
    (codec P repr binary context columnsFit) n where
  leaf_node := role_ranges_disjoint P repr binary context columnsFit
  nodes first second _ firstBound _ secondBound different left right :=
    node_positions_ne P repr binary context columnsFit first second
      (lt_of_lt_of_le firstBound columnsFit) (lt_of_lt_of_le secondBound columnsFit)
      different left right

end LfzkV2.Standalone.MerkleWireCodec
