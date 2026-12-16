import LfzkV2.Standalone.ZeroKnowledge.FrontendSimulationAnswers
import LfzkV2.Standalone.ZeroKnowledge.FrontendCompilerTransport
import LfzkV2.Standalone.ZeroKnowledge.FrontendHonestRows

/-! The public simulation's stateful sumcheck compiler sees the same answer
window as the canonical runtime (`Current.ZeroKnowledge.Frontend.SimulationMessages`
for one field). The frontend state and its consumed answers are constructed
by the protocol; no transcript-match or row-equivalence certificate is
supplied here. -/
noncomputable section
namespace LfzkV2.Standalone.ZeroKnowledge.Frontend.SimulationMessages
open LfzkV2.Current hiding LayerPayload
open LfzkV2.Current.ZeroKnowledge LfzkV2.Current.ZeroKnowledge.Frontend
open SumcheckV2
open scoped Classical
set_option maxRecDepth 4096

variable {c : Standalone.CertifiedProfile} {B C : Type} [Field B] [Fintype B] [DecidableEq B] [Algebra (ZMod 2) B]
variable (S : Runtime c B)
variable (samples : CompleteSimulation.Samples B C)
variable {publicCount : ℕ} (fmt : Format S.g B publicCount)
variable (binaryRequest : (Fin publicCount → Bool) → Fin fmt.binaryPublic → B)
variable (metadata : fmt.RequestMetadata C)
variable (request : fmt.Request) (root : Digest)
variable (H : CompleteSimulation.Point S (Key := fmt.Key) (Base := fmt.Base) → Digest × C)
variable (initial : Digest) (coins : CompleteSimulation.Coins S)
local notation "W" => fmt.node binaryRequest metadata request root
local notation "selected" => CompleteSimulation.selectedState S samples W H
  (fmt.context request root) coins.fingerprints
local notation "result" => CompleteSimulation.simulate S samples W H (fmt.context request root) coins
local notation "proof" => (Standalone.Proof.mk (CompleteFrontendBody.body S root result) (fun _ => 0) :
  Replay.Output S.g B (OpeningBody.Authentication S.g))
local notation "point" => TranscriptV2.Chain.point
  (Replay.Encoding.chain (fmt.encoding binaryRequest metadata request) initial)
  proof H (Fin.val (Standalone.Geometry.batchingIndex S.g))

theorem stage_ranks :
    (selected).rank.val = S.g.binaryStart ∧
      (CompleteSimulation.binaryReplay S samples W H selected
        (simulateCircuit S.binary.circuit coins.binary)).2.rank.val = ApplicationPrefix.packingIndex S.g := by
  have first := SimulationWrites.selected_properties S samples W H (fmt.context request root) coins.fingerprints
  have cap := SimulationWrites.capacity S
  have last := SimulationWrites.binary_properties S samples W H selected
    (simulateCircuit S.binary.circuit coins.binary) (by rw [first.1,cap]; omega)
  refine ⟨first.1,?_⟩
  rw [last.1,first.1,Frontend.ScheduleLength.circuitFuel_roles S.plan .binary]
  rfl

theorem binary_messages :
    let circuit := S.binary.circuit
    let payload := simulateCircuit S.binary.circuit coins.binary
    let ids := S.binary.padPlan
    messagesFromSetup circuit
      (CompleteSimulation.binaryReplay S samples W H selected (simulateCircuit S.binary.circuit coins.binary)).1
        payload =
      FrontendReplay.read samples.binary samples.binaryNonzero circuit ids payload
        (ApplicationPrefix.frontendTape point ((point).priorAnswers H) samples.fallback S.g.binaryStart
          (FrontendReplay.slots circuit)) := by
  have rank : (selected).rank.val = S.g.binaryStart :=
    (stage_ranks S samples fmt binaryRequest metadata request root H coins).1
  have fits : (selected).rank.val+Frontend.ScheduleLength.circuitFuel S.plan false ≤ S.g.roles.length := by
    rw [rank,SimulationWrites.capacity S]
    change 1+_ ≤ _
    omega
  have message := CompilerTransport.messages
    (g := S.g) (F' := B) (Authentication := OpeningBody.Authentication S.g)
    (Equiv.refl B) W H samples.binary samples.binaryNonzero samples.fallback
    S.plan S.binary.padPlan (simulateCircuit S.binary.circuit coins.binary)
    selected (result).state fits
    (SimulationAnswers.binary_future S samples W H (fmt.context request root) coins)
  rw [CanonicalSimulation.batching_tape S samples fmt
    binaryRequest metadata request root H initial coins,rank] at message
  exact message.trans (AnswerTape.frontend_read H samples.binary samples.binaryNonzero samples.fallback
    S.binary.circuit S.binary.padPlan (simulateCircuit S.binary.circuit coins.binary) point S.g.binaryStart).symm

end LfzkV2.Standalone.ZeroKnowledge.Frontend.SimulationMessages
