import LfzkV2.Current.ApplicationViews
import LfzkV2.Standalone.StatementCompiler
import LfzkV2.Standalone.ApplicationSetup
import LfzkV2.Standalone.Schedule

/-! Affine statement dimensions follow from the existing compiler and public
circuit topology (`Current.ZeroKnowledge.Frontend.StatementShape` for one
field). Entries add no terminal rows; the frontend has two packing rows and
precisely two selection rows. No caller supplies an equation-count
certificate. -/
noncomputable section
namespace LfzkV2.Standalone.ZeroKnowledge.Frontend.StatementShape
open LfzkV2.Current
open SumcheckV2 Standalone.ApplicationSetup
open scoped Classical

theorem layers_stages {F : Type} {out input : ℕ} {circuit : Layered.Circuit F out input}
    (plan : FrontendSchedule.Plan F circuit) : circuit.layers = plan.frontend.stages.length := by
  induction plan with
  | input => rfl
  | inputEntry => rfl
  | layer _ _ ih =>
      simp only [Layered.Circuit.layers,FrontendSchedule.Plan.frontend,List.length_cons,ih]
      omega
  | entryLayer _ _ _ _ ih =>
      simp only [Layered.Circuit.layers,FrontendSchedule.Plan.frontend,List.length_cons,ih]
      omega

theorem packed_rows_length {B I J Slot Pad C : Type} [Field B] [Fintype B] [Algebra (ZMod 2) B]
    [Fintype I] [DecidableEq I] [Fintype J]
    (setup : FrontendVerifier.PackedSetup B I J Slot Pad)
    (payload : Layered.Replay.Payload setup.circuit) (decode : C → ℕ → B)
    (nonzero : C → Linear.TerminalSampling.Nonzero B) (answers : ℕ → C)
    (U delta : I → B) (A : B) :
    (setup.prepare payload decode nonzero answers U delta A).rows.length = setup.circuit.layers+2 := by
  have length := ApplicationViews.buildFrom_length zeroClaim
    (setup.circuit.proof (FrontendReplay.read decode nonzero setup.circuit setup.plan payload answers) 0)
    (FrontendVerifier.constraints setup.circuit setup.plan payload decode nonzero answers)
    (FrontendVerifier.constraints_built setup.circuit setup.plan payload decode nonzero answers)
  rw [ApplicationViews.circuit_proof_length] at length
  simpa only [Frontend.Packed.rows,FrontendVerifier.PackedSetup.prepare,Layered.Packed.virtualRows,Linear.Packed.rows,
    LfzkV2.Packed.Statement.rows,List.length_append,List.length_map,List.length_cons,List.length_nil]
      using congrArg (·+2) length

variable {B C : Type} [Field B] [Fintype B] [DecidableEq B] [Algebra (ZMod 2) B]
variable (binary : BinaryPublic B) (data : BinaryData binary C)

theorem decoded_frontends (system) (decoded : ApplicationSetup.decode binary data = some system) :
    system.binary = data.frontend := by
  unfold ApplicationSetup.decode at decoded
  split at decoded
  · cases Option.some.inj decoded
    rfl
  · contradiction

theorem decoded_rows (system) (decoded : ApplicationSetup.decode binary data = some system) :
    system.binary.rows = data.frontend.rows ∧ system.binaryLayout = CellLayout.selected binary.cells := by
  unfold ApplicationSetup.decode at decoded
  split at decoded
  · cases Option.some.inj decoded
    exact ⟨rfl,rfl⟩
  · contradiction

theorem decoded_counts (plan : FrontendSchedule.Plan B binary.circuit)
    (g : Standalone.Geometry) (geometry : g.binary = plan.frontend)
    (degree : g.packingDegree = binary.degree)
    (coinsB : WitnessSelection.Coins B binary.Original) (targetB : B × B)
    (system) (decoded : ApplicationSetup.decode binary data = some system) :
    (system.binary.rows ++ FingerprintRows.rows
      (fun i => system.binaryLayout (.inl i)) (fun i => system.binaryLayout (.inr i)) coinsB targetB).length =
        g.affineRows := by
  have frontends := decoded_frontends binary data system decoded
  have count := packed_rows_length binary.setup data.payload data.decode data.nonzero data.answers
    data.U data.delta data.A
  have layers := layers_stages plan
  rw [← geometry] at layers
  have nontrivial : g.packingDegree ≠ 1 := by rw [degree]; have := binary.degree_gt; omega
  rw [List.length_append,frontends]
  change (binary.setup.prepare data.payload data.decode data.nonzero data.answers data.U data.delta data.A).rows.length+2 = _
  rw [count]
  change binary.circuit.layers+2+2 = _
  rw [layers]
  simp only [Standalone.Geometry.affineRows,if_neg nontrivial]

theorem compile_success (plan : FrontendSchedule.Plan B binary.circuit)
    (g : Standalone.Geometry) (geometry : g.binary = plan.frontend)
    (degree : g.packingDegree = binary.degree)
    {k s n t : ℕ} (first : Current.Application.FieldBackend B k s n t)
    (layout : Fin (binary.cells+2) ↪ (Fin first.backend.nw × Fin first.backend.q))
    (coinsB : WitnessSelection.Coins B binary.Original) (targetB : B × B)
    (system) (decoded : ApplicationSetup.decode binary data = some system) :
    ∃ compiled, StatementCompiler.compile first system layout g.affineRows coinsB targetB = some compiled := by
  have counts := decoded_counts binary data plan g geometry degree coinsB targetB system decoded
  unfold StatementCompiler.compile Current.StatementCompiler.equationIndex
  rw [dif_pos counts.symm]
  exact ⟨_,rfl⟩

end LfzkV2.Standalone.ZeroKnowledge.Frontend.StatementShape
