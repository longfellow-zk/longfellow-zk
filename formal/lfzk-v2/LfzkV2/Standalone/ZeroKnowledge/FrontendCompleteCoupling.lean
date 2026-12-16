import LfzkV2.Standalone.ZeroKnowledge.CompleteFrontend

/-! Coin changes at the actual causal frontend stages
(`Current.ZeroKnowledge.Frontend.CompleteCoupling` for one field). These
preserve the whole public state, not merely polynomial marginals: compiler
output, later metadata and subsequent oracle keys are deterministic functions
of the same preserved payloads. No abstract reader-agreement or privacy
premise occurs. -/
noncomputable section
namespace LfzkV2.Standalone.ZeroKnowledge.Frontend.CompleteCoupling
open LfzkV2.Current hiding LayerPayload
open LfzkV2.Current.ZeroKnowledge LfzkV2.Current.ZeroKnowledge.Frontend
open SumcheckV2
open scoped Classical

variable {c : Standalone.CertifiedProfile} {B : Type} [Field B] [Fintype B] [DecidableEq B] [Algebra (ZMod 2) B]
variable (S : Runtime c B) {Key Base C : Type}
variable (samples : CompleteSimulation.Samples B C)
variable (base : CompleteSimulation.BaseWriter S (Base := Base) (C := C))
variable (H : CompleteSimulation.Point S (Key := Key) (Base := Base) → Digest × C)

def binaryEquiv (selected : CompleteSimulation.State S (Key := Key) (Base := Base) (C := C))
    (inputs : Cube S.binary.input → B) :
    CircuitTape S.binary.circuit ≃ CircuitTape S.binary.circuit :=
  (CompleteHonest.binaryMessageEquiv S samples base H selected inputs).trans
    (circuitPayloadEquiv S.binary.circuit).symm

theorem binaryEquiv_payload (selected : CompleteSimulation.State S (Key := Key) (Base := Base) (C := C))
    (inputs : Cube S.binary.input → B) (pads : CircuitTape S.binary.circuit) :
    simulateCircuit S.binary.circuit (binaryEquiv S samples base H selected inputs pads) =
      CompleteHonest.binaryMessageEquiv S samples base H selected inputs pads :=
  (circuitPayloadEquiv S.binary.circuit).apply_symm_apply _

end LfzkV2.Standalone.ZeroKnowledge.Frontend.CompleteCoupling
