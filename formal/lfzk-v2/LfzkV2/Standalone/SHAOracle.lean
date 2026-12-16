import LfzkV2.Current.SHAOracle
import LfzkV2.Standalone.MerkleWireCodec

/-! The one-field part of `Current.SHAOracle`: the standalone column tree's
leaf and node inputs lie in the Merkle domain. The domain itself and the
generic oracle splitting are reused. -/
noncomputable section
namespace LfzkV2.Standalone.SHAOracle
open LfzkV2.Current
open Current.SHAOracle (merkleDomain)

variable {k s n t : ℕ} (P : Joint.Participant k s n t)
variable {F' : Type}
variable (repr : ProofBodyCodec.Representations F')
variable (binary : F' ≃ P.Carrier)
variable (context : Digest) (fits : n ≤ 2^64)

theorem leaf_in_domain (value : Current.MerkleWireCodec.Salt n × (Joint.Single.family P).Leaf) :
    merkleDomain ((MerkleWireCodec.codec P repr binary context fits).leafEnc value) := by
  left
  rw [MerkleWireCodec.leaf_encode]
  refine ⟨List.ofFn context ++ TranscriptV2.Framing.encodeLE 8 value.1.1.val ++ List.ofFn value.1.2 ++
    (MerkleWireCodec.physical P repr binary).encode ((MerkleWireCodec.physicalLeafEquiv P).symm value.2),?_⟩
  simp only [List.append_assoc]

theorem node_in_domain (value : Digest × Digest) (index : ℕ := 0) :
    merkleDomain ((MerkleWireCodec.codec P repr binary context fits).nodeEnc index value) := by
  right
  rw [MerkleWireCodec.node_encode]
  exact ⟨List.ofFn context ++ TranscriptV2.Framing.encodeLE 8 index ++ List.ofFn value.1 ++ List.ofFn value.2,
    by simp only [List.append_assoc]⟩

end LfzkV2.Standalone.SHAOracle
