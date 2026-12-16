import LfzkV2.Current.StrandMerkleMissingQueries
import LfzkV2.Standalone.StrandRecordedReplay
import LfzkV2.Standalone.StrandMerkleDomains
import LfzkV2.Current.StrandMerkleSelector
import LfzkV2.Standalone.Replay

/-! The one-field part of `Current.StrandMerkleSelector`; the generic part is imported. -/
noncomputable section
namespace LfzkV2.Standalone.StrandMerkleSelector
open LfzkV2.Current
open Merkle Merkle.Indexed TranscriptV2
open StrandMerkleMissingQueries
open scoped Classical
open LfzkV2.Current.StrandMerkleSelector
section Reader
variable {g : Standalone.Geometry} {F' : Type} {Auth Key Fresh C : Type}
variable {capacity blocks : ℕ}
variable (wire : NodeWire) (bodyCodec : WholeCodec (Body g F' Auth))
variable (encoding : Replay.Encoding g F' Auth Key (QueryRuntime.Block capacity Fresh) C)
variable (fallback : C) (proof : Replay.Output g F' Auth) (trace : StrandRecordedReplay.Trace)
variable (sample : Replay.Point g F' Auth Key (QueryRuntime.Block capacity Fresh) →
  Merkle.RandomOracle.Tree Strand.Word Digest (Option C) blocks)
variable (index : ℕ)

variable {k s n t : ℕ}
variable (P : Joint.Participant k s n t)
variable (repr : ProofBodyCodec.Representations F')
variable (binary : F' ≃ P.Carrier)
variable (context : Digest) (columnsFit : n ≤ 2^64)
local notation "codec" => MerkleWireCodec.codec P repr binary context columnsFit
local notation "dec" => MerkleWireCodec.decoders P repr binary context columnsFit

variable [Inhabited (Joint.Single.family P).Leaf]
variable (indices : C → (Fin t ↪ Fin n))
variable (raw : OrderedOpening.Raw t MerkleNonce (Joint.Single.family P).Leaf Digest)
variable (cut : StrandRecordedReplay.Trace) (root : Digest)
variable (fallbackPath : SelectedPath (Enc := Bytes) (n := n) (Salt := MerkleWireCodec.Salt n)
  (M := (Joint.Single.family P).Leaf) (D := Digest))

def recordedSelect (H : Strand.Oracle) : SelectedPath (Enc := Bytes) (n := n)
    (Salt := MerkleWireCodec.Salt n) (M := (Joint.Single.family P).Leaf) (D := Digest) :=
  select (codec) (dec) (fun column nonce => (column,nonce)) indices fallback raw cut root fallbackPath
    (StrandRecordedReplay.read wire bodyCodec encoding fallback proof trace sample H index)

/-- Outside missing transcript nodes, the selected path belongs to the
same ordered opening that the actual verifier decodes. The only extra
choice is which disagreeing column to inspect in the soundness argument. -/
theorem recordedSelect_spec (initial : Digest) (H : Strand.Oracle)
    (independent : ∀ i first second, encoding.block proof i first = encoding.block proof i second)
    (sound : ∀ entry ∈ trace, H entry.1 = entry.2)
    (known : ∀ i ≤ index, ∃ digest,
      ((StrandRuntime.history wire bodyCodec ((encoding.chain initial).point proof
        (TranscriptV2.StrandVerifier.oracle (StrandRuntime.history wire bodyCodec) sample fallback H) i)).input.encode,
        digest) ∈ trace)
    (claim : MH.OpeningClaim n (MerkleWireCodec.Salt n) (Joint.Single.family P).Leaf Digest)
    (decoded : OrderedOpening.decode (fun column nonce => (column,nonce))
      (indices ((TranscriptV2.StrandVerifier.oracle (StrandRuntime.history wire bodyCodec) sample fallback H)
        ((encoding.chain initial).point proof
          (TranscriptV2.StrandVerifier.oracle (StrandRuntime.history wire bodyCodec) sample fallback H) index)).2)
      raw = some claim)
    (different : ∃ column, column ∈ claim.I ∧ messages (dec) cut root n column ≠ claim.a column) :
    let path := recordedSelect wire bodyCodec encoding fallback proof trace sample index
      P repr binary context columnsFit indices raw cut root fallbackPath H
    path.toOpeningClaim = claim ∧ path.root = root ∧ path.cut = cut ∧
      messages (dec) path.cut path.root n path.column ≠ path.a path.column := by
  apply select_spec (codec) (dec) (fun column nonce => (column,nonce)) indices fallback raw cut root fallbackPath
  · rw [StrandRecordedReplay.read_eq wire bodyCodec encoding fallback proof trace sample initial independent
      H index sound known]
    exact decoded
  · exact different

end Reader
end LfzkV2.Standalone.StrandMerkleSelector
