import LfzkV2.Standalone.CanonicalRequest
import LfzkV2.Standalone.ZeroKnowledge.FrontendCanonicalState
import LfzkV2.Standalone.ZeroKnowledge.FrontendBodyState
import LfzkV2.Standalone.ZeroKnowledge.FrontendAnswerTape

/-! The public frontend simulator's next query is the canonical batching
query reconstructed from its complete frontend body. All prefix writes,
earlier answers and link feedback are derived, not supplied certificates. -/
noncomputable section
namespace LfzkV2.Standalone.ZeroKnowledge.Frontend.CanonicalSimulation
open LfzkV2.Current hiding LayerPayload
open LfzkV2.Current.ZeroKnowledge LfzkV2.Current.ZeroKnowledge.Frontend

open SumcheckV2 Standalone.ApplicationSetup ConcreteSetup
open scoped Classical
variable {c : Standalone.CertifiedProfile} {B C : Type} [Field B] [Fintype B] [DecidableEq B] [Algebra (ZMod 2) B]
variable (S : Runtime c B)
variable (samples : CompleteSimulation.Samples B C)
variable {publicCount : ℕ} (fmt : Format S.g B publicCount)
variable (binaryRequest : (Fin publicCount → Bool) → Fin fmt.binaryPublic → B)
variable (metadata : fmt.RequestMetadata C)
variable (request : fmt.Request) (root : Digest)
variable (H : CompleteSimulation.Point S
  (Key := fmt.Key) (Base := fmt.Base) → Digest × C)

theorem batching_query (initialLink : Digest) (coins : CompleteSimulation.Coins S) :
    let base := fmt.node binaryRequest metadata request root
    let result := CompleteSimulation.simulate S samples base H
      (fmt.context request root) coins
    let proof : CanonicalRequest.Output (g := S.g) (F' := B) :=
        ⟨CompleteFrontendBody.body S root result,fun _ => 0⟩
    let inside : result.state.rank.val < S.g.roles.length := by
      rw [(SimulationWrites.simulate_properties S samples base H _ coins).1]
      exact S.g.batchingIndex.isLt
    CompleteTranscript.query base result.state inside =
      ((fmt.encoding binaryRequest metadata request).chain initialLink).point
        proof H S.g.batchingIndex.val := by
  let base := fmt.node binaryRequest metadata request root
  let result := CompleteSimulation.simulate S samples base H
    (fmt.context request root) coins
  let proof : CanonicalRequest.Output (g := S.g) (F' := B) :=
    ⟨CompleteFrontendBody.body S root result,fun _ => 0⟩
  have properties := SimulationWrites.simulate_properties S samples base H
    (fmt.context request root) coins
  have inside : result.state.rank.val < S.g.roles.length := by
    rw [properties.1]
    exact S.g.batchingIndex.isLt
  have good := SimulationHistory.simulate_good S samples base H (fmt.context request root) coins
  have written := BodyState.stored_writes S samples base H root (fmt.context request root) coins
  have pending := BodyState.pending_write S samples base H root (fmt.context request root) coins inside
  have same := CanonicalState.query_eq fmt binaryRequest metadata request
    proof H initialLink result.state inside good written pending
  exact same.trans (congrArg
    (fun n => ((fmt.encoding binaryRequest metadata request).chain initialLink).point proof H n)
    properties.1)

theorem batching_tape (initialLink : Digest) (coins : CompleteSimulation.Coins S) :
    let base := fmt.node binaryRequest metadata request root
    let result := CompleteSimulation.simulate S samples base H
      (fmt.context request root) coins
    let proof : CanonicalRequest.Output (g := S.g) (F' := B) :=
        ⟨CompleteFrontendBody.body S root result,fun _ => 0⟩
    AnswerTape.lookup samples.fallback result.state = AnswerTape.pointLookup H samples.fallback
      (((fmt.encoding binaryRequest metadata request).chain initialLink).point
        proof H S.g.batchingIndex.val) := by
  let base := fmt.node binaryRequest metadata request root
  let result := CompleteSimulation.simulate S samples base H
    (fmt.context request root) coins
  have properties := SimulationWrites.simulate_properties S samples base H
    (fmt.context request root) coins
  have inside : result.state.rank.val < S.g.roles.length := by
    rw [properties.1]
    exact S.g.batchingIndex.isLt
  have good := SimulationHistory.simulate_good S samples base H
    (fmt.context request root) coins
  have readback := AnswerTape.query_lookup base H samples.fallback
    (fmt.context request root) result.state inside good
  rw [batching_query S samples fmt
    binaryRequest metadata request root H initialLink coins] at readback
  exact readback

end LfzkV2.Standalone.ZeroKnowledge.Frontend.CanonicalSimulation
