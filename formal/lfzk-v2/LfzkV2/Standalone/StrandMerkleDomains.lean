import LfzkV2.Standalone.MerkleWireCodec
import TranscriptV2.StrandEncoding
import LfzkV2.Current.StrandMerkleDomains
import LfzkV2.Standalone.Replay

/-! The one-field part of `Current.StrandMerkleDomains`; the generic part is imported. -/
namespace LfzkV2.Standalone.StrandMerkleDomains
open LfzkV2.Current
open TranscriptV2
open LfzkV2.Current.StrandMerkleDomains
variable {k s n t : ℕ} {F' : Type}
variable (P : Joint.Participant k s n t)
variable (repr : ProofBodyCodec.Representations F')
variable (binary : F' ≃ P.Carrier)
variable (context : Digest) (columnsFit : n ≤ 2^64)

local notation "codec" => MerkleWireCodec.codec P repr binary context columnsFit

theorem input_ne_leaf (input : Strand.Input)
    (value : MerkleWireCodec.Salt n × (Joint.Single.family P).Leaf) :
    input.encode ≠ (codec).leafEnc value := by
  apply input_ne_merkleHead
  rw [MerkleWireCodec.leaf_encode]
  rfl

theorem input_ne_node (input : Strand.Input) (index : ℕ) (children : Digest × Digest) :
    input.encode ≠ (codec).nodeEnc index children := by
  apply input_ne_merkleHead
  rw [MerkleWireCodec.node_encode]
  rfl

end LfzkV2.Standalone.StrandMerkleDomains
