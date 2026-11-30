import LfzkV2.Current.ZeroKnowledge.Backend
import LfzkV2.Standalone.ConcreteSetup

/-! Selected frontend cells enter the logical tableau of width `k - t` in
their physical array order (`Current.ZeroKnowledge.BackendCells` for one
field and any certified profile). The last row's unused cells are zero; the
`t` random prefix coordinates belong to backend masking and are not part of
this logical array. Both fingerprint masks are retained. -/
noncomputable section
namespace LfzkV2.Standalone.ZeroKnowledge.BackendCells
open LfzkV2.Current LfzkV2.Current.ZeroKnowledge
open LigeroFamily
open scoped Classical

variable {F : Type} [Field F] {c : Standalone.CertifiedProfile}

def tableau {cells : ℕ} (flat : Fin (cells+2) → F) :
    Backend.Cells F (ConcreteSetup.rows c cells) (ConcreteSetup.width c) := fun row column =>
  if inside : ConcreteSetup.width c*row.val+column.val < cells+2 then
    flat ⟨ConcreteSetup.width c*row.val+column.val,inside⟩ else 0

variable (ht : c.t < c.k)

theorem primary_read {cells : ℕ} (flat : Fin (cells+2) → F) (i : Fin (cells+2)) :
    tableau flat (CellLayout.primary (ConcreteSetup.width_pos ht) (ConcreteSetup.rows_capacity ht cells) i).1
      (CellLayout.primary (ConcreteSetup.width_pos ht) (ConcreteSetup.rows_capacity ht cells) i).2 = flat i := by
  have index : ConcreteSetup.width c*(i.val/ConcreteSetup.width c)+i.val%ConcreteSetup.width c = i.val :=
    Nat.div_add_mod i.val (ConcreteSetup.width c)
  unfold tableau
  change (if inside : ConcreteSetup.width c*(i.val/ConcreteSetup.width c)+i.val%ConcreteSetup.width c < cells+2 then
    flat ⟨ConcreteSetup.width c*(i.val/ConcreteSetup.width c)+i.val%ConcreteSetup.width c,inside⟩ else 0) = flat i
  simp only [index,dif_pos i.isLt]

end LfzkV2.Standalone.ZeroKnowledge.BackendCells
