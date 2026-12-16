import LfzkV2.Current.BackendChallenges
import LfzkV2.Standalone.JointResponse

/-! The standalone batching coin (`Current.BackendChallenges` for one field).
The raw field block is a bijective encoding of the coin (`fieldEquiv`), read in
one phase (`read`); both are reused. Only the balanced decoder over that block
is restated here. -/
noncomputable section
namespace LfzkV2.Standalone.BackendChallenges
open LfzkV2.Current Current.BackendChallenges
open Current.Application (FieldBackend FieldBackend.participant FieldBackend.indexed)

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {k s n t : ℕ}
variable (P : FieldBackend F k s n t)

/-- Uniform raw evaluation vectors give uniform formal coins; the
interpolation and physical-order adapter introduces no sampling correction. -/
def decoder {C : Type} [Fintype C] (count : ℕ) (positive : 0 < k)
    (raw : BalancedDecoder C (Fin (size count P.backend.nw P.backend.s) → F)) :
    BalancedDecoder C (JointResponse.Coin (P.indexed count).participant) where
  decode answer := fieldEquiv P count positive (raw.decode answer)
  fiber := raw.fiber
  fiber_bound coin := by
    convert raw.fiber_bound ((fieldEquiv P count positive).symm coin) using 1
    congr 1
    ext answer
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Equiv.apply_eq_iff_eq_symm_apply]
  balanced := by
    rw [← Fintype.card_congr (fieldEquiv P count positive)]
    exact raw.balanced

end LfzkV2.Standalone.BackendChallenges
