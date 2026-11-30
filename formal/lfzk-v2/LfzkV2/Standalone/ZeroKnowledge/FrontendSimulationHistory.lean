import LfzkV2.Standalone.ZeroKnowledge.FrontendHistory
import LfzkV2.Standalone.ZeroKnowledge.CompleteFrontend

/-! Every public frontend stage preserves the exact write/link/answer
history (`Current.ZeroKnowledge.Frontend.SimulationHistory` for one field).
The proof follows the existing protocol stages, with no additional queries
and no complete-body input to the generator. -/
noncomputable section
namespace LfzkV2.Standalone.ZeroKnowledge.Frontend.SimulationHistory
open LfzkV2.Current hiding LayerPayload
open LfzkV2.Current.ZeroKnowledge LfzkV2.Current.ZeroKnowledge.Frontend
open SumcheckV2
open scoped Classical

variable {c : Standalone.CertifiedProfile} {B : Type} [Field B] [Fintype B] [DecidableEq B] [Algebra (ZMod 2) B]
variable (S : Runtime c B) {Key Base C : Type}
variable (samples : CompleteSimulation.Samples B C)
variable (base : CompleteSimulation.BaseWriter S (Base := Base) (C := C))
variable (H : CompleteSimulation.Point S (Key := Key) (Base := Base) → Digest × C)

theorem selected_good (context : Key) (fingerprints : B × B) :
    History.Good base H context (CompleteSimulation.selectedState S samples base H context fingerprints) := by
  apply History.bind_good
  apply History.step_good
  exact History.initial_good base H context samples.fallback

theorem binary_good (context : Key) (start : CompleteSimulation.State S (Key := Key) (Base := Base) (C := C))
    (payload : Layered.Replay.Payload S.binary.circuit) (good : History.Good base H context start) :
    History.Good base H context (CompleteSimulation.binaryReplay S samples base H start payload).2 :=
  History.circuit_good base H (Equiv.refl B) samples.binary samples.binaryNonzero
    S.plan S.binary.padPlan payload false context start good

theorem simulate_good (context : Key) (coins : CompleteSimulation.Coins S) :
    History.Good base H context (CompleteSimulation.simulate S samples base H context coins).state := by
  apply History.bind_good
  apply History.step_good
  apply History.bind_good
  apply binary_good
  exact selected_good S samples base H context coins.fingerprints

end LfzkV2.Standalone.ZeroKnowledge.Frontend.SimulationHistory
