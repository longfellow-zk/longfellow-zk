import LfzkV2.Standalone.ZeroKnowledge.BackendCells

/-! Honest frontend rows compile to the exact backend statement
(`Current.ZeroKnowledge.BackendStatement` for one field). The tableau,
addresses, fingerprint rows and equation order are constructed here.
Ordinary frontend/fingerprint equations suffice; no backend statement
satisfaction or independently supplied row-equivalence certificate is
assumed. -/
noncomputable section
namespace LfzkV2.Standalone.ZeroKnowledge.BackendStatement
open LfzkV2.Current LfzkV2.Current.ZeroKnowledge
open SumcheckV2 LigeroFamily WitnessSelection
open Current.Application (FieldBackend)
open scoped Classical

variable {c : Standalone.CertifiedProfile} (ht : c.t < c.k)

section Rows
variable {F Slot Equations : Type} [Field F] [Fintype Equations]
variable {cells : ℕ}

theorem rows_satisfied (flat : Fin (cells+2) → F) (slot : Slot → Fin (cells+2))
    (rows : List (LinearRow Slot F)) (equations : Equations ≃ Fin rows.length)
    (holds : RowsHold rows (flat ∘ slot)) :
    (LfzkV2.Backend.statement (fun equation => LfzkV2.Backend.remap
      (rows.get (equations equation))
      (LfzkV2.Backend.linearAddress (fun index =>
        CellLayout.primary (ConcreteSetup.width_pos ht) (ConcreteSetup.rows_capacity ht cells)
          (slot index))))).Satisfies
      (Backend.logical (BackendCells.tableau (c := c) flat)) := by
  apply (LfzkV2.Backend.statement_satisfies_iff _ _).mpr
  constructor
  · intro equation
    rw [LfzkV2.Backend.eval_remap]
    have readback : LfzkV2.Backend.read (Backend.logical (BackendCells.tableau (c := c) flat)) ∘
        LfzkV2.Backend.linearAddress (fun index =>
          CellLayout.primary (ConcreteSetup.width_pos ht) (ConcreteSetup.rows_capacity ht cells)
            (slot index)) = flat ∘ slot := by
      funext index
      exact BackendCells.primary_read ht flat (slot index)
    rw [readback]
    exact holds _ (List.get_mem _ _)
  · intro row
    exact Fin.elim0 row

end Rows

variable {B I J PadB C : Type} [Field B] [Fintype B] [DecidableEq B] [Algebra (ZMod 2) B]
variable [Fintype I] [DecidableEq I] [Fintype J]
variable {cellsB : ℕ} (nodes : Fin (c.k+c.n) ↪ B)
variable (A : Standalone.Application.System B I J (Fin (cellsB+2)) PadB (Fin cellsB) C)

/-- The public addresses are the runtime's actual layout of width `k - t`. -/
def addresses : Fin (cellsB+2) ↪ (Fin (ConcreteSetup.backend ht nodes cellsB).backend.nw ×
    Fin (ConcreteSetup.backend ht nodes cellsB).backend.q) :=
  CellLayout.primary (ConcreteSetup.width_pos ht) (ConcreteSetup.rows_capacity ht cellsB)

omit [Fintype B] [DecidableEq B] [Algebra (ZMod 2) B] in
theorem addresses_checked :
    StatementCompiler.addresses (ConcreteSetup.backend ht nodes cellsB) cellsB =
      some (addresses ht nodes) := by
  unfold StatementCompiler.addresses
  rw [dif_pos]
  · rfl
  · exact ⟨ConcreteSetup.width_pos ht,ConcreteSetup.rows_capacity ht cellsB⟩

variable (countB : ℕ) (coinsB : WitnessSelection.Coins B (Fin cellsB)) (targetB : B × B)

theorem compile_satisfies
    (result : Standalone.Application.StatementData A ((ConcreteSetup.backend ht nodes cellsB).indexed countB))
    (compiled : StatementCompiler.compile (ConcreteSetup.backend ht nodes cellsB) A
      (addresses ht nodes) countB coinsB targetB = some result)
    (flatB : Fin (cellsB+2) → B)
    (binaryRows : RowsHold (A.binary.rows ++ FingerprintRows.rows
      (fun i => A.binaryLayout (.inl i)) (fun j => A.binaryLayout (.inr j)) coinsB targetB) flatB) :
    result.statement.Satisfies (Backend.logical (BackendCells.tableau (c := c) flatB)) := by
  have fields := StatementCompiler.compile_fields (ConcreteSetup.backend ht nodes cellsB) A
    (addresses ht nodes) countB coinsB targetB result compiled
  have binaryHeld : RowsHold (A.binary.rows ++ FingerprintRows.rows
      (fun i => A.binaryLayout (.inl i)) (fun j => A.binaryLayout (.inr j)) result.coinsB result.targetB) flatB := by
    rw [fields.2.1,fields.2.2]
    exact binaryRows
  change (LfzkV2.Backend.statement (fun equation => LfzkV2.Backend.remap
    ((A.binary.rows ++ FingerprintRows.rows (fun i => A.binaryLayout (.inl i))
      (fun j => A.binaryLayout (.inr j)) result.coinsB result.targetB).get (result.equationsB equation))
    (LfzkV2.Backend.linearAddress result.primaryB))).Satisfies _
  rw [fields.1]
  exact rows_satisfied ht flatB id _ result.equationsB binaryHeld

end LfzkV2.Standalone.ZeroKnowledge.BackendStatement
