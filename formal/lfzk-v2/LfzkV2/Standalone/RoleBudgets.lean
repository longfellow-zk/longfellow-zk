import LfzkV2.Standalone.ApplicationCharging
import LfzkV2.Standalone.BackendOracle
import LfzkV2.Standalone.BackendPositions

/-! Numerical role budgets of the standalone proof (`Current.RoleBudgets` for
one field). Application and backend positions are disjoint; the parent slot
includes the grouped high-response cost before taking one maximum. -/
noncomputable section
namespace LfzkV2.Standalone.RoleBudgets
open LfzkV2.Current
open RecursivePolygero ProfileAnalysis Standalone.ApplicationCharging Finset
open scoped Classical

variable {g : Standalone.Geometry} {Context Block Link Body B : Type}
variable [Fintype B]
variable {L k s n t : ℕ}
variable (P : Joint.Participant k s n t)
variable (encode : JointResponse.Response P → Block) (cutoff : ℕ) (ε : ℚ)
local notation "Point" => Input g.roles Context Block Link Body

def openingBudget : ℚ := ε + ((cutoff+s-1).choose t : ℚ)/n.choose t

def budget (pc : ProfileParameters P.backend) (point : Point) : ℚ :=
  ApplicationCharging.budget (B := B) (L := L) point +
    BackendOracle.singleBudget P g.batchingIndex_next encode
      pc.rankError (openingBudget (s := s) (n := n) (t := t) cutoff ε) point

variable [Fintype Context] [Fintype Block] [Fintype Link]
variable [DecidableEq (Input g.roles Context Block Link Body)]
local notation "Parent" => BackendQueries.Parent g.roles Context Block Link g.batchingIndex

/-- Public numerical bounds suffice to close the global role maximum.
At the backend's two actual positions the application dispatch is zero;
at every other position both backend contributions are zero. -/
theorem point_budget_le (hencode : Function.Injective encode)
    (pc : ProfileParameters P.backend) (highBudget total : ℚ)
    (happ : ∀ role, roundBudget B L role ≤ total)
    (hp : pc.rankError+highBudget ≤ total)
    (ho : openingBudget (s := s) (n := n) (t := t) cutoff ε ≤ total)
    (ht : 0 ≤ total) (point : Point) :
    budget (B := B) (L := L) P encode cutoff ε pc point +
      (∑ parent : Parent, if parent.point = point then highBudget else 0) ≤ total := by
  have hb := BackendOracle.point_budget P g.batchingIndex_next encode
    pc.rankError (openingBudget (s := s) (n := n) (t := t) cutoff ε)
    highBudget total hp ho ht point
  have hzero (h : point.rank = g.batchingIndex.val ∨ point.rank = g.openingIndex.val) :
      ApplicationCharging.budget (B := B) (L := L) point = 0 := by
    cases point with
    | round i history block =>
        rcases h with h | h
        · have hi : i = g.batchingIndex := Fin.ext h
          subst i
          simp only [ApplicationCharging.budget, g.get_batchingIndex, roundBudget]
        · have hi : i = g.openingIndex := Fin.ext h
          subst i
          simp only [ApplicationCharging.budget, g.get_openingIndex, roundBudget]
    | finalSeal history body => rfl
  unfold budget
  by_cases hbatch : point.rank = g.batchingIndex.val
  · rw [hzero (Or.inl hbatch), zero_add]
    exact hb
  · by_cases hopen : point.rank = g.batchingIndex.val+1
    · rw [hzero (Or.inr (hopen.trans g.openingIndex_val.symm)), zero_add]
      exact hb
    · rw [BackendOracle.singleBudget_zero_of_rank P g.batchingIndex_next encode hencode
        pc.rankError (openingBudget (s := s) (n := n) (t := t) cutoff ε)
        point hbatch hopen]
      have hparent := BackendOracle.parent_mass (i := g.batchingIndex) highBudget point
      rw [BackendOracle.parentOf_none_of_rank point hbatch] at hparent
      rw [hparent, add_zero, add_zero]
      cases point with
      | round i history block => exact happ (g.roles.get i)
      | finalSeal history body => exact ht

end LfzkV2.Standalone.RoleBudgets
