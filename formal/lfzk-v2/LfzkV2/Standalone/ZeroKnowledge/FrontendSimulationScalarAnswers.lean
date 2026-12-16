import LfzkV2.Standalone.ZeroKnowledge.FrontendSimulationAnswers

/-! Read back the packing answer from the final frontend tape
(`Current.ZeroKnowledge.Frontend.SimulationScalarAnswers` for one field:
there is no rescaling or conversion). This is the actual existing squeeze;
no new query or semantic row correspondence is supplied to this bridge. -/
noncomputable section
namespace LfzkV2.Standalone.ZeroKnowledge.Frontend.SimulationScalarAnswers
open LfzkV2.Current hiding LayerPayload
open LfzkV2.Current.ZeroKnowledge LfzkV2.Current.ZeroKnowledge.Frontend
open SumcheckV2 AnswerTape
open scoped Classical

variable {c : Standalone.CertifiedProfile} {B : Type} [Field B] [Fintype B] [DecidableEq B] [Algebra (ZMod 2) B]
variable (S : Runtime c B) {Key Base C : Type}
variable (samples : CompleteSimulation.Samples B C)
variable (base : CompleteSimulation.BaseWriter S (Base := Base) (C := C))
variable (H : CompleteSimulation.Point S (Key := Key) (Base := Base) → Digest × C)

theorem packing_values (context : Key) (coins : CompleteSimulation.Coins S) :
    let selected := CompleteSimulation.selectedState S samples base H context coins.fingerprints
    let read := CompleteSimulation.binaryReplay S samples base H selected
      (simulateCircuit S.binary.circuit coins.binary)
    let result := CompleteSimulation.simulate S samples base H context coins
    result.delta = (fun i => samples.binary (lookup samples.fallback result.state read.2.rank.val) i.val) := by
  let selected := CompleteSimulation.selectedState S samples base H context coins.fingerprints
  let read := CompleteSimulation.binaryReplay S samples base H selected
    (simulateCircuit S.binary.circuit coins.binary)
  let packing := Packing.simulate S.binary.basis (CompleteSimulation.pivot S) coins.packing
  let pending := CompleteTranscript.bind read.2 fun writes => { writes with packingU := some (fun i => (packing.1 i).val) }
  let packed := CompleteTranscript.step base H pending
  have finalRank := (SimulationWrites.simulate_properties S samples base H context coins).1
  have inside : pending.rank.val < S.g.roles.length := by
    by_contra outside
    have stopped : packed.2.rank.val = pending.rank.val := by
      simp only [packed,CompleteTranscript.step,dif_neg outside]
    have done : packed.2.rank.val = S.g.batchingIndex.val := finalRank
    have bound := S.g.batchingIndex.isLt
    omega
  have extended : Extends samples.fallback packed.2
      (CompleteSimulation.simulate S samples base H context coins).state :=
    bind_extends samples.fallback packed.2 _
  have answer := step_answer_into base H samples.fallback pending
    (CompleteSimulation.simulate S samples base H context coins).state inside extended
  funext i
  exact congrArg (fun value => samples.binary value i.val) answer

end LfzkV2.Standalone.ZeroKnowledge.Frontend.SimulationScalarAnswers
