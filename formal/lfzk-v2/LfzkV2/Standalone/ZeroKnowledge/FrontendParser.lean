import LfzkV2.Standalone.ApplicationViewReplay
import LfzkV2.Standalone.ZeroKnowledge.CompleteFrontendBody
import LfzkV2.Standalone.ZeroKnowledge.FrontendRoleWrites

/-! Required frontend fields are recovered from the actual canonical query
history (`Current.ZeroKnowledge.Frontend.Parser` for one field). These
readback facts hold independently of the simulator's state correspondence
and before any verifier-acceptance assumption. -/
noncomputable section
namespace LfzkV2.Standalone.ZeroKnowledge.Frontend.Parser
open LfzkV2.Current hiding LayerPayload
open LfzkV2.Current.ZeroKnowledge LfzkV2.Current.ZeroKnowledge.Frontend
open SumcheckV2
open scoped Classical

variable {g : Standalone.Geometry} {F' C : Type}
variable {publicCount : ℕ} (fmt : Format g F' publicCount)
variable (binaryRequest : (Fin publicCount → Bool) → Fin fmt.binaryPublic → F')
variable (metadata : fmt.RequestMetadata C)
variable (request : fmt.Request) (initial : Digest)
local notation "Encoding" => fmt.encoding binaryRequest metadata request
variable (proof : Replay.Output g F' (OpeningBody.Authentication g))
variable (H : fmt.Point → Digest × C)

theorem readAt {X : Type} (n : ℕ) (bounded : n ≤ g.roles.length)
    (i : Fin g.roles.length) (past : i.val ≤ n)
    (read : ProtocolWrites.Fresh g F' → Option X) :
    (((Encoding).chain initial).point proof H n).readAt i.val (read ∘ Prod.snd) =
      read (ProtocolWrites.fresh proof.body i) := by
  rw [Replay.Encoding.readAt_replay _ _ _ _ _ bounded i past]
  exact congrArg read (fmt.block_fresh binaryRequest metadata request proof.body i _)

theorem strictAnswer (n : ℕ) (bounded : n ≤ g.roles.length) (q : ℕ) (past : q<n) :
    ApplicationPrefix.strictAnswer (((Encoding).chain initial).point proof H n)
      ((((Encoding).chain initial).point proof H n).priorAnswers H) q =
        some (H (((Encoding).chain initial).point proof H q)).2 :=
  ApplicationViewReplay.strictAnswer_replay Encoding initial proof H n q bounded past

theorem read_fingerprints (n : ℕ) (bounded : n ≤ g.roles.length) (past : g.binaryStart ≤ n) :
    (((Encoding).chain initial).point proof H n).readAt g.binaryStart
      (fun block => block.2.fingerprints) = some proof.body.fingerprints := by
  have bound : g.binaryStart < g.roles.length := by
    have length := g.roles_length
    simp only [Standalone.Geometry.binaryStart]
    omega
  erw [readAt fmt binaryRequest metadata request initial proof H n bounded
    ⟨g.binaryStart,bound⟩ past (fun fresh => fresh.fingerprints)]
  simp only [ProtocolWrites.fresh,↓reduceIte]

theorem read_packingU (n : ℕ) (bounded : n ≤ g.roles.length)
    (nontrivial : g.packingDegree ≠ 1) (past : ApplicationPrefix.packingIndex g ≤ n) :
    (((Encoding).chain initial).point proof H n).readAt (ApplicationPrefix.packingIndex g)
      (fun block => block.2.packingU) = (ProtocolWrites.packingPair proof.body).map Prod.fst := by
  have bound : ApplicationPrefix.packingIndex g < g.roles.length := by
    have length := g.roles_length
    rw [if_neg nontrivial] at length
    simp only [ApplicationPrefix.packingIndex,Standalone.Geometry.binaryStart]
    omega
  let i : Fin g.roles.length := ⟨ApplicationPrefix.packingIndex g,bound⟩
  have role : g.roles.get i = .packing :=
    Option.some.inj ((List.getElem?_eq_getElem (l := g.roles) bound).symm.trans
      (RuntimeShape.packing_get g nontrivial))
  erw [readAt fmt binaryRequest metadata request initial proof H n bounded i past (fun fresh => fresh.packingU)]
  simp only [ProtocolWrites.fresh,role,↓reduceIte]

theorem read_packingA (n : ℕ) (bounded : n ≤ g.roles.length) (past : g.batchingIndex.val ≤ n) :
    (((Encoding).chain initial).point proof H n).readAt g.batchingIndex.val
      (fun block => block.2.packingA) = (ProtocolWrites.packingPair proof.body).map Prod.snd := by
  erw [readAt fmt binaryRequest metadata request initial proof H n bounded g.batchingIndex past
    (fun fresh => fresh.packingA)]
  simp only [ProtocolWrites.fresh,g.get_batchingIndex,↓reduceIte]

theorem mapMessage_id {E : Type} (message : Layered.Replay.Message E) :
    Current.ApplicationPrefix.mapMessage id message = message := by cases message <;> rfl

theorem binary_wire (n : ℕ) (bounded : n ≤ g.roles.length)
    (q : Fin (g.binary.roles .binary).length) (past : g.binaryStart+q.val ≤ n) :
    ApplicationPrefix.wire (((Encoding).chain initial).point proof H n) id g.binaryStart q.val =
      some ((Prefix.roleWrite proof.body.binary ((g.binary.roles .binary).get q)).getD .empty) := by
  unfold ApplicationPrefix.wire
  erw [readAt fmt binaryRequest metadata request initial proof H n bounded
    (g.binaryIndex q) past (fun fresh => some (Current.ApplicationPrefix.mapMessage id fresh.frontend))]
  rw [ProtocolWrites.fresh,g.binary_role_get]
  exact congrArg some ((mapMessage_id _).trans (Prefix.role_message proof.body _
    (RuntimeShape.frontend_side .binary g.binary _ (List.get_mem _ q))).symm)

theorem role_stream_cast {E : Type} (first second : Frontend) (same : first = second)
    (side : Side) (body : FrontendPayload E first) :
    (first.roles side).map (Prefix.roleWrite body) =
      (second.roles side).map (Prefix.roleWrite (Eq.mp (congrArg (FrontendPayload E) same) body)) := by
  subst second
  rfl

section Participant
variable {out input : ℕ} {circuit : Layered.Circuit F' out input}
variable (plan : FrontendSchedule.Plan F' circuit) (shapeEq : g.binary = plan.frontend)

def payload : Layered.Replay.Payload circuit :=
  (CompleteShape.bodyEquiv plan).symm (Eq.mp (congrArg (FrontendPayload F') shapeEq) proof.body.binary)

theorem messages [Field F'] (n : ℕ) (bounded : n ≤ g.roles.length)
    (past : g.binaryStart+FrontendReplay.slots circuit ≤ n) :
    Current.ApplicationPrefix.Messages.read circuit
      (ApplicationPrefix.wire (((Encoding).chain initial).point proof H n) id g.binaryStart) =
        some (payload proof plan shapeEq) := by
  let decoded := payload proof plan shapeEq
  have encoded : Eq.mp (congrArg (FrontendPayload F') shapeEq) proof.body.binary =
      CompleteShape.bodyEquiv plan decoded := (CompleteShape.bodyEquiv plan).apply_symm_apply _ |>.symm
  have stream := role_stream_cast g.binary plan.frontend shapeEq .binary proof.body.binary
  rw [encoded,← Prefix.circuit_roles] at stream
  unfold Current.ApplicationPrefix.Messages.read
  rw [Current.ApplicationPrefix.Messages.readFrom_congr circuit _
    (fun q => some (FrontendTranscript.write circuit decoded q)) 0 (by
      intro q _ upper
      have qlt : q < (g.binary.roles .binary).length := by
        rw [shapeEq,← plan.slots_eq_roles_length .binary]
        omega
      let index : Fin (g.binary.roles .binary).length := ⟨q,qlt⟩
      have actual := binary_wire fmt binaryRequest metadata request initial proof H
        n bounded index (by change g.binaryStart+q ≤ n; omega)
      have slot := congrArg (fun items => (items[q]?).map (fun item => item.getD .empty)) stream
      simp only [List.getElem?_map,List.getElem?_eq_getElem qlt,Option.map_some] at slot
      exact actual.trans (slot.trans (Prefix.circuit_wire plan decoded q (by omega))))]
  exact Current.ApplicationPrefix.Messages.read_write circuit decoded

end Participant

end LfzkV2.Standalone.ZeroKnowledge.Frontend.Parser
