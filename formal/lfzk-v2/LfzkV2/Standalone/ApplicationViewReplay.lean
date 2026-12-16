import LfzkV2.Standalone.ApplicationViewFrontend

/-! Completed application packets are stable along actual verifier replay
(`Current.ApplicationViewReplay` for one field). Earlier reads recover the
same bound blocks and oracle answers at every later prefix; answers outside
the frontend's public window are absent from the packet. -/
noncomputable section
namespace LfzkV2.Standalone.ApplicationViewReplay
open LfzkV2.Current SumcheckV2 Standalone.ApplicationSetup

variable {g : Standalone.Geometry} {F' Auth Key Base C : Type}
local notation "Point" => Replay.Point g F' Auth Key (Base × ProtocolWrites.Fresh g F')
variable (e : Replay.Encoding g F' Auth Key (Base × ProtocolWrites.Fresh g F') C)
variable (initialLink : Digest) (proof : Replay.Output g F' Auth)

/-- A strict-past read returns the actual answer at that earlier boundary. -/
theorem strictAnswer_replay (H : Point → Digest × C) (n q : ℕ) (hn : n ≤ g.roles.length) (hq : q < n) :
    ApplicationPrefix.strictAnswer ((e.chain initialLink).point proof H n)
      (((e.chain initialLink).point proof H n).priorAnswers H) q =
      some (H ((e.chain initialLink).point proof H q)).2 := by
  have hr := (e.chain initialLink).point_rank proof H hn
  change Input.rank _ = n at hr
  unfold ApplicationPrefix.strictAnswer
  rw [dif_pos (by rw [hr]; exact hq)]
  congr 1
  exact congrArg (fun p => (H p).2)
    (e.point_priorPoints initialLink proof H n hn ⟨q,hq⟩)

theorem strictAnswer_replay_eq (H : Point → Digest × C) (n m q : ℕ)
    (hn : n ≤ g.roles.length) (hm : m ≤ g.roles.length) (hqn : q < n) (hqm : q < m) :
    ApplicationPrefix.strictAnswer ((e.chain initialLink).point proof H n)
        (((e.chain initialLink).point proof H n).priorAnswers H) q =
      ApplicationPrefix.strictAnswer ((e.chain initialLink).point proof H m)
        (((e.chain initialLink).point proof H m).priorAnswers H) q := by
  rw [strictAnswer_replay e initialLink proof H n q hn hqn,
    strictAnswer_replay e initialLink proof H m q hm hqm]

/-- Once the frontend's window is in the strict past, its bounded answer tape
is identical at every later prefix. -/
theorem frontendTape_replay_eq (H : Point → Digest × C) (fallback : C) (n m start slots : ℕ)
    (hn : n ≤ g.roles.length) (hm : m ≤ g.roles.length)
    (hwn : start+slots ≤ n) (hwm : start+slots ≤ m) :
    ApplicationPrefix.frontendTape ((e.chain initialLink).point proof H n)
        (((e.chain initialLink).point proof H n).priorAnswers H) fallback start slots =
      ApplicationPrefix.frontendTape ((e.chain initialLink).point proof H m)
        (((e.chain initialLink).point proof H m).priorAnswers H) fallback start slots := by
  funext q
  by_cases hq : q < slots
  · simp only [ApplicationPrefix.frontendTape,if_pos hq,ApplicationPrefix.answerTape]
    rw [strictAnswer_replay_eq e initialLink proof H n m (start+q) hn hm (by omega) (by omega)]
  · simp only [ApplicationPrefix.frontendTape,if_neg hq]

/-- Completed prover-message parsing is independent of the later prefix. -/
theorem messages_replay_eq {F : Type} {out input : ℕ}
    (field : F' → F) (circuit : Layered.Circuit F out input)
    (H : Point → Digest × C) (n m start : ℕ) (hn : n ≤ g.roles.length) (hm : m ≤ g.roles.length)
    (hwn : start+FrontendReplay.slots circuit ≤ n)
    (hwm : start+FrontendReplay.slots circuit ≤ m) :
    Current.ApplicationPrefix.Messages.read circuit
        (ApplicationPrefix.wire ((e.chain initialLink).point proof H n) field start) =
      Current.ApplicationPrefix.Messages.read circuit
        (ApplicationPrefix.wire ((e.chain initialLink).point proof H m) field start) := by
  apply Current.ApplicationPrefix.Messages.readFrom_congr
  intro q _ hq
  exact ApplicationViews.wire_replay_eq e field initialLink proof H n m start q hn hm
    (by omega) (by omega) (by omega)

/-- Auxiliary writes are recovered from the same recorded block at every
later prefix. -/
theorem readAt_replay_eq {X : Type} (H : Point → Digest × C)
    (read : Base × ProtocolWrites.Fresh g F' → Option X)
    (n m q : ℕ) (hn : n ≤ g.roles.length) (hm : m ≤ g.roles.length)
    (hq : q < g.roles.length) (hqn : q ≤ n) (hqm : q ≤ m) :
    ((e.chain initialLink).point proof H n).readAt q read =
      ((e.chain initialLink).point proof H m).readAt q read := by
  rw [e.readAt_replay initialLink proof H n hn ⟨q,hq⟩ hqn,
    e.readAt_replay initialLink proof H m hm ⟨q,hq⟩ hqm]

section Binary
variable {B : Type} [Field B] [Fintype B] [DecidableEq B] [Algebra (ZMod 2) B]
variable (binary : BinaryPublic B) (fallback : C)

omit [Fintype B] [DecidableEq B] in
/-- Packing reads the same completed frontend that was reconstructed at the
late batching prefix. Its earlier packet needs neither delta nor A. -/
theorem readBinaryPacket_from_late (H : Point → Digest × C) (n m : ℕ)
    (hn : n ≤ g.roles.length) (hm : m ≤ g.roles.length)
    (degree : g.packingDegree = binary.degree)
    (field : F' → B) (binaryDecode : C → ℕ → B)
    (binaryNonzero : C → Linear.TerminalSampling.Nonzero B)
    (binaryData : BinaryData binary C)
    (hbinaryWindow : g.binaryStart+FrontendReplay.slots binary.circuit ≤ n)
    (hbinary : ApplicationPrefix.readBinary binary degree field binaryDecode binaryNonzero fallback
      ((e.chain initialLink).point proof H m)
      (((e.chain initialLink).point proof H m).priorAnswers H) = some binaryData) :
    ApplicationViews.readBinaryPacket binary field fallback
        ((e.chain initialLink).point proof H n)
        (((e.chain initialLink).point proof H n).priorAnswers H) =
      some { payload := binaryData.payload, answers := binaryData.answers } := by
  have hs := ApplicationPrefix.readBinary_spec binary degree field binaryDecode binaryNonzero
    fallback _ _ binaryData hbinary
  have hrn := (e.chain initialLink).point_rank proof H hn
  have hrm := (e.chain initialLink).point_rank proof H hm
  change Input.rank _ = n at hrn
  change Input.rank _ = m at hrm
  have hlateWindow : g.binaryStart+FrontendReplay.slots binary.circuit ≤ m := by
    simpa only [hrm] using hs.1
  have hmessages := messages_replay_eq e initialLink proof field binary.circuit H
    n m g.binaryStart hn hm hbinaryWindow hlateWindow
  have htape := frontendTape_replay_eq e initialLink proof H fallback n m g.binaryStart
    (FrontendReplay.slots binary.circuit) hn hm hbinaryWindow hlateWindow
  unfold ApplicationViews.readBinaryPacket
  rw [if_pos (show g.binaryStart+FrontendReplay.slots binary.circuit ≤
    ((e.chain initialLink).point proof H n).rank by rw [hrn]; exact hbinaryWindow)]
  rw [hmessages,hs.2.2.2.2.1,htape,← hs.2.2.2.2.2.2.2]
  rfl

omit [DecidableEq B] in
/-- The packing packet is the source equation of the parsed frontend plus
the already-bound U vector; its construction never needs delta or A. -/
theorem readPackingPacket_of_readBinaryPacket (degree : g.packingDegree = binary.degree)
    (field : F' → B) (binaryDecode : C → ℕ → B)
    (binaryNonzero : C → Linear.TerminalSampling.Nonzero B)
    (binaryData : BinaryData binary C)
    (point : Point) (past : Fin point.rank → C)
    (hpacket : ApplicationViews.readBinaryPacket binary field fallback point past =
        some { payload := binaryData.payload, answers := binaryData.answers })
    (hdecode : binaryData.decode = binaryDecode) (hnonzero : binaryData.nonzero = binaryNonzero)
    (U : Fin g.packingDegree → F')
    (hreadU : point.readAt (ApplicationPrefix.packingIndex g) (fun block => block.2.packingU) = some U)
    (hU : binaryData.U = fun i => field (U (Fin.cast degree.symm i))) :
    ApplicationViews.readPackingPacket binary degree field binaryDecode binaryNonzero fallback point past =
      some { source := binaryData.frontend.source, values := ApplicationViews.binaryValues binary
             U := binaryData.U } := by
  unfold ApplicationViews.readPackingPacket
  rw [hpacket]
  simp only [Option.bind_eq_bind,Option.bind_some,hreadU]
  rw [← hdecode,← hnonzero,← hU]
  rfl

end Binary
end LfzkV2.Standalone.ApplicationViewReplay
