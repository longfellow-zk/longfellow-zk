import LfzkV2.Standalone.ZeroKnowledge.FrontendCanonicalSimulation
import LfzkV2.Standalone.ZeroKnowledge.FrontendSetupAnswerTape

/-! Later frontend stages preserve every earlier challenge answer
(`Current.ZeroKnowledge.Frontend.SimulationAnswers` for one field). These
relations connect the compiler at each stage to the final canonical answer
tape, without reconstructing the circuit from a semantic certificate. -/
noncomputable section
namespace LfzkV2.Standalone.ZeroKnowledge.Frontend.SimulationAnswers
open LfzkV2.Current hiding LayerPayload
open LfzkV2.Current.ZeroKnowledge LfzkV2.Current.ZeroKnowledge.Frontend
open SumcheckV2 AnswerTape
open scoped Classical

variable {c : Standalone.CertifiedProfile} {B : Type} [Field B] [Fintype B] [DecidableEq B] [Algebra (ZMod 2) B]
variable (S : Runtime c B) {Key Base C : Type}
variable (samples : CompleteSimulation.Samples B C)
variable (base : CompleteSimulation.BaseWriter S (Base := Base) (C := C))
variable (H : CompleteSimulation.Point S (Key := Key) (Base := Base) → Digest × C)

theorem binary_future (context : Key) (coins : CompleteSimulation.Coins S) :
    let selected := CompleteSimulation.selectedState S samples base H context coins.fingerprints
    let binaryRead := CompleteSimulation.binaryReplay S samples base H selected
      (simulateCircuit S.binary.circuit coins.binary)
    Extends samples.fallback binaryRead.2 (CompleteSimulation.simulate S samples base H context coins).state := by
  exact (bind_extends samples.fallback _ _).trans
    ((step_extends base H samples.fallback _).trans (bind_extends samples.fallback _ _))

theorem selected_future (context : Key) (coins : CompleteSimulation.Coins S) :
    Extends samples.fallback
      (CompleteSimulation.selectedState S samples base H context coins.fingerprints)
      (CompleteSimulation.simulate S samples base H context coins).state := by
  exact (readSetup_extends base H (Equiv.refl B) samples.binary samples.binaryNonzero samples.fallback
    S.plan S.binary.padPlan (simulateCircuit S.binary.circuit coins.binary) _ false).trans
      (binary_future S samples base H context coins)

theorem first_future (context : Key) (coins : CompleteSimulation.Coins S) :
    Extends samples.fallback
      (CompleteTranscript.step base H (CompleteTranscript.initial context samples.fallback)).2
      (CompleteSimulation.simulate S samples base H context coins).state := by
  exact (bind_extends samples.fallback _ _).trans (selected_future S samples base H context coins)

end LfzkV2.Standalone.ZeroKnowledge.Frontend.SimulationAnswers
