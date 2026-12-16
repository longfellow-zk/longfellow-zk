import LfzkV2.Standalone.ZeroKnowledge.FrontendHistory

/-! Identifying the final stored write prefix with the actual proof body
identifies its whole history with canonical verifier replay. The statement
uses the public request serializer, including metadata and actual link
feedback. It does not ask an earlier round to inspect future proof F'. -/
noncomputable section
namespace LfzkV2.Standalone.ZeroKnowledge.Frontend.CanonicalState
open LfzkV2.Current hiding LayerPayload
open LfzkV2.Current.ZeroKnowledge LfzkV2.Current.ZeroKnowledge.Frontend

open scoped Classical
variable {g : Standalone.Geometry} {F' : Type} {C : Type}
variable {publicCount : ℕ} (fmt : Format g F' publicCount)
variable (binaryRequest : (Fin publicCount → Bool) → Fin fmt.binaryPublic → F')
variable (metadata : fmt.RequestMetadata C)
variable (request : fmt.Request)
variable (proof : Replay.Output g F' (OpeningBody.Authentication g))
local notation "e" => fmt.encoding binaryRequest metadata request
local notation "base" => fmt.node binaryRequest metadata
  request proof.body.commitment

theorem block (i : Fin g.roles.length) (past : Fin i.val → C) :
    (e).block proof i past =
      (base i (Format.writes proof.body i) past,ProtocolWrites.fresh proof.body i) :=
  fmt.encoding_block_node binaryRequest metadata request proof i past

variable (H : CompleteTranscript.Point (g := g) (F' := F')
  (Authentication := OpeningBody.Authentication g) (Key := fmt.Key)
  (Base := fmt.Base) → Digest × C)
variable (initialLink : Digest)

theorem matches_of_writes
    (state : CompleteTranscript.State g F' (fmt.Key)
      (fmt.Base) C)
    (good : History.Good base H (fmt.context request proof.body.commitment) state)
    (written : ∀ i, state.writes i = ProtocolWrites.fresh proof.body
      ⟨i.val,by have := i.isLt; have := state.rank.isLt; omega⟩) :
    CanonicalPrefix.Matches e proof initialLink H state := by
  exact History.valid_replay base H e proof initialLink (ProtocolWrites.fresh proof.body)
    (block fmt binaryRequest metadata request proof)
    state.rank.val (by have := state.rank.isLt; omega) state.history state.past state.writes good written

theorem query_eq
    (state : CompleteTranscript.State g F' (fmt.Key)
      (fmt.Base) C)
    (inside : state.rank.val < g.roles.length)
    (good : History.Good base H (fmt.context request proof.body.commitment) state)
    (written : ∀ i, state.writes i = ProtocolWrites.fresh proof.body
      ⟨i.val,by have := i.isLt; have := state.rank.isLt; omega⟩)
    (pending : state.pending = ProtocolWrites.fresh proof.body ⟨state.rank.val,inside⟩) :
    CompleteTranscript.query base state inside = ((e).chain initialLink).point proof H state.rank.val := by
  have matching := matches_of_writes fmt binaryRequest metadata
    request proof H initialLink state good written
  have log : state.writes = fun i => ProtocolWrites.fresh proof.body
      ⟨i.val,by have := i.isLt; have := state.rank.isLt; omega⟩ := funext written
  have current : CompleteTranscript.currentBlock base state inside =
      (e).block proof ⟨state.rank.val,inside⟩ state.past := by
    change (base ⟨state.rank.val,inside⟩ (Fin.snoc state.writes state.pending) state.past,state.pending) = _
    rw [log,pending]
    exact CompleteWire.currentBlock_body fmt binaryRequest metadata
      request proof ⟨state.rank.val,inside⟩ state.history state.past state.lastAnswer
  rw [CanonicalPrefix.point_eq base e proof state inside current,matching]
  rfl

end LfzkV2.Standalone.ZeroKnowledge.Frontend.CanonicalState
