import LfzkV2.Current.StatementCompiler
import LfzkV2.Standalone.ZkJoint

/-! The concrete affine-statement handoff of the standalone proof
(`Current.StatementCompiler` for one field). Public capacity checks construct
cell addresses; the compiler checks the completed row count and appends both
fingerprint equations. `FieldBackend.indexed` and `equationIndex` are reused. -/
noncomputable section
namespace LfzkV2.Standalone.StatementCompiler
open RecursivePolygero WitnessSelection LfzkV2.Current
open Current.Application (FieldBackend FieldBackend.participant FieldBackend.indexed)
open Current.StatementCompiler (equationIndex)
open scoped Classical

variable {B : Type} [Field B] {k s n t cellsB : ℕ}

/-- Public addresses, constructed once from numerical capacities. -/
def addresses (P : FieldBackend B k s n t) (cellsB : ℕ) :
    Option (Fin (cellsB+2) ↪ (Fin P.backend.nw × Fin P.backend.q)) :=
  if h : 0 < P.backend.q ∧ cellsB+2 ≤ P.backend.nw*P.backend.q then
    some (CellLayout.primary h.1 h.2)
  else none

variable {I J PadB C : Type} [Fintype B] [DecidableEq B] [Algebra (ZMod 2) B]
  [Fintype I] [DecidableEq I] [Fintype J]
variable (P : FieldBackend B k s n t)
variable (A : Application.System B I J (Fin (cellsB+2)) PadB (Fin cellsB) C)

/-- Construct the exact final statement. A shape mismatch rejects; both mask
cells and both fingerprint rows are mandatory in every successful branch. -/
def compile (layout : Fin (cellsB+2) ↪ (Fin P.backend.nw × Fin P.backend.q)) (countB : ℕ)
    (coinsB : Coins B (Fin cellsB)) (targetB : B × B) :
    Option (Application.StatementData A (P.indexed countB)) := do
  let equationsB ← equationIndex countB
    (A.binary.rows ++ FingerprintRows.rows (fun i => A.binaryLayout (.inl i))
      (fun j => A.binaryLayout (.inr j)) coinsB targetB).length
  pure {
    primaryB := layout
    coinsB := coinsB
    targetB := targetB
    equationsB := equationsB }

theorem compile_fields (layout : Fin (cellsB+2) ↪ (Fin P.backend.nw × Fin P.backend.q)) (countB : ℕ)
    (coinsB : Coins B (Fin cellsB)) (targetB : B × B)
    (result : Application.StatementData A (P.indexed countB))
    (h : compile P A layout countB coinsB targetB = some result) :
    result.primaryB = layout ∧ result.coinsB = coinsB ∧ result.targetB = targetB := by
  unfold compile at h
  cases hb : equationIndex countB
      (A.binary.rows ++ FingerprintRows.rows (fun i => A.binaryLayout (.inl i))
        (fun j => A.binaryLayout (.inr j)) coinsB targetB).length with
  | none => simp only [hb] at h; contradiction
  | some equationsB =>
      simp only [hb, pure] at h
      cases h
      exact ⟨rfl, rfl, rfl⟩

/-- The same physical map serves early witness selection and late affine
authentication; no oracle or fingerprint challenge enters the projection. -/
def selected (layout : Fin (cellsB+2) ↪ (Fin P.backend.nw × Fin P.backend.q))
    (countB cutoffB : ℕ) {Key : Type}
    (binaryLayout : (Fin cellsB ⊕ Fin 2) ≃ Fin (cellsB+2)) :
    Current.ZkJoint.SelectedField (P.indexed countB).participant (Fin cellsB) Key where
  view := fun _ => FingerprintRows.view (P.indexed countB).backend layout
    (fun i => binaryLayout (.inl i)) (fun j => binaryLayout (.inr j))
  cutoff := cutoffB

end LfzkV2.Standalone.StatementCompiler
