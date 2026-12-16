import LfzkV2.Standalone.ZeroKnowledge.FrontendBodyWrites

/-! The generated frontend's stored writes are exactly the complete body
prefix. Together with its causal history invariant, this identifies the
actual next query with the canonical batching query used by the verifier. -/
noncomputable section
namespace LfzkV2.Standalone.ZeroKnowledge.Frontend.BodyState
open LfzkV2.Current hiding LayerPayload
open LfzkV2.Current.ZeroKnowledge LfzkV2.Current.ZeroKnowledge.Frontend

open SumcheckV2 Standalone.ApplicationSetup ConcreteSetup
open scoped Classical

variable {c : Standalone.CertifiedProfile} {B : Type} [Field B] [Fintype B] [DecidableEq B] [Algebra (ZMod 2) B]
variable (S : Runtime c B) {Key Base C : Type}
variable (samples : CompleteSimulation.Samples B C)
variable (base : CompleteSimulation.BaseWriter S (Base := Base) (C := C))
variable (H : CompleteSimulation.Point S (Key := Key) (Base := Base) → Digest × C)

theorem stored_writes (root : Digest) (context : Key) (coins : CompleteSimulation.Coins S) :
    let result := CompleteSimulation.simulate S samples base H context coins
    ∀ i, result.state.writes i = ProtocolWrites.fresh
      (CompleteFrontendBody.body S root result)
      ⟨i.val,by have := i.isLt; have := result.state.rank.isLt; omega⟩ := by
  let result := CompleteSimulation.simulate S samples base H context coins
  let body := CompleteFrontendBody.body S root result
  have properties := SimulationWrites.simulate_properties S samples base H context coins
  have logs := properties.2.1.trans
    (BodyWrites.simulated_bodyPrefix S samples base H root context coins)
  let desired := fun i : Fin result.state.rank.val => ProtocolWrites.fresh body
    ⟨i.val,by have := i.isLt; have := result.state.rank.isLt; omega⟩
  have reindex : List.ofFn desired = List.ofFn (fun i : Fin
      S.g.batchingIndex.val =>
      ProtocolWrites.fresh body
        ⟨i.val,i.isLt.trans S.g.batchingIndex.isLt⟩) := by
    simpa only [desired,Fin.val_cast] using List.ofFn_congr properties.1 desired
  have same : result.state.writes = desired := List.ofFn_injective (logs.trans reindex.symm)
  exact fun i => congrFun same i

theorem pending_write (root : Digest) (context : Key) (coins : CompleteSimulation.Coins S)
    (inside : (CompleteSimulation.simulate S samples base H context coins).state.rank.val <
      S.g.roles.length) :
    let result := CompleteSimulation.simulate S samples base H context coins
    result.state.pending = ProtocolWrites.fresh (CompleteFrontendBody.body S root result)
      ⟨result.state.rank.val,inside⟩ := by
  let result := CompleteSimulation.simulate S samples base H context coins
  have properties := SimulationWrites.simulate_properties S samples base H context coins
  have index : (⟨result.state.rank.val,inside⟩ : Fin
      S.g.roles.length) =
      S.g.batchingIndex := Fin.ext properties.1
  dsimp only
  rw [index]
  exact properties.2.2.trans (BodyWrites.raw_pending S root result.raw).symm

end LfzkV2.Standalone.ZeroKnowledge.Frontend.BodyState
