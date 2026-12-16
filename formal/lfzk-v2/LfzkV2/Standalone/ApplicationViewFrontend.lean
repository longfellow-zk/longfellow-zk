import LfzkV2.Standalone.ApplicationViews

/-! Actual replay supplies the partial frontend views used by query-local
charging. Only already-bound prover messages are retained; future messages
are completed by the parser's fixed zero stream. -/
noncomputable section
namespace LfzkV2.Standalone.ApplicationViews
open LfzkV2.Current
open ApplicationSetup WitnessSelection SumcheckV2

section LocalTransfer
open ApplicationOracle ApplicationCharging
variable {roles : List Role} {Key Block Link Body C Oracle B IB F Pad : Type}
variable [Field B] [DecidableEq B] [Fintype IB]
variable [Field F] [Fintype F] [DecidableEq F] [Fintype C]
variable (S : SelectionSource roles Key Block Link Body C Oracle B IB)

/-- A parsed local view charges the actual frontend failure once its bound
message prefix and selected cells are identified. No future messages or
future oracle answers participate in this transfer. -/
theorem frontendBad_of_prefix
    (read : (point : Input roles Key Block Link Body) → (Fin point.rank → C) →
      Option (FrontendView F Pad (WitnessSelection.Candidate B IB) (Input roles Key Block Link Body) C))
    (point : Input roles Key Block Link Body) (H : Input roles Key Block Link Body → Link × C)
    (answer : C) (view : FrontendView F Pad (WitnessSelection.Candidate B IB)
      (Input roles Key Block Link Body) C)
    (hread : read point (point.priorAnswers H) = some view)
    (w : WitnessSelection.Candidate B IB)
    (actualPayload : Layered.Replay.Payload view.data.circuit) (actualAnswers : ℕ → C)
    (hstart : view.data.start ≤ point.rank)
    (hselected : S.selected point H = some w)
    (hanswers : ∀ j, j ≤ point.rank-view.data.start → actualAnswers j =
      point.answersWith H answer view.data.fallback (view.data.start+j))
    (hmessages : ∀ role, FrontendReplay.queryIndex view.data.circuit role 0 ≤ point.rank-view.data.start →
      Layered.Replay.layerMessage view.data.circuit actualPayload role =
        Layered.Replay.layerMessage view.data.circuit (view.data.payload point) role)
    (hbad : FrontendReplay.BadAt view.data.decode view.data.nonzero view.data.circuit view.data.plan
      actualPayload actualAnswers (view.data.inputs w) (view.data.pads w) (point.rank-view.data.start)) :
    frontendBad S read point H answer := by
  rw [frontendBad,hread]
  refine ⟨hstart,?_⟩
  exact SelectedFrontendOracle.bad_of_prefix S.lists S.coins S.responses S.oracle
    view.data.circuit view.data.plan view.data.payload view.data.inputs view.data.pads
    view.data.decode view.data.nonzero view.data.start view.data.fallback point H answer
    w actualPayload actualAnswers hselected hanswers hmessages hbad

end LocalTransfer

section AnswerTransfer
variable {g : Standalone.Geometry} {F' : Type} {Auth Key Base C : Type}
local notation "Point" => Input g.roles Key (Base × ProtocolWrites.Fresh g F') Digest
  (Body g F' Auth)

/-- A completed frontend tape contains exactly the actual earlier answers,
including the answer at the current local test. Its future entries are not
needed to identify that test. -/
theorem frontendTape_eq_answersWith
    (e : Replay.Encoding g F' Auth Key (Base × ProtocolWrites.Fresh g F') C)
    (initialLink : Digest) (proof : Replay.Output g F' Auth) (H : Point → Digest × C)
    (current later start slots : ℕ) (hc : current ≤ g.roles.length) (hl : later ≤ g.roles.length)
    (hstart : start ≤ current) (hcl : current < later) (hslot : current-start < slots)
    (fallback : C) (j : ℕ) (hj : j ≤ current-start) :
    ApplicationPrefix.frontendTape ((e.chain initialLink).point proof H later)
        (((e.chain initialLink).point proof H later).priorAnswers H) fallback start slots j =
      ((e.chain initialLink).point proof H current).answersWith H
        (H ((e.chain initialLink).point proof H current)).2 fallback (start+j) := by
  have hrank := (e.chain initialLink).point_rank proof H hl
  change Input.rank _ = later at hrank
  have hlt : start+j < ((e.chain initialLink).point proof H later).rank := by rw [hrank]; omega
  rw [ApplicationPrefix.frontendTape,if_pos (show j < slots by omega),
    ApplicationPrefix.answerTape_eq _ _ _ _ _ hlt]
  change (H (((e.chain initialLink).point proof H later).priorPoints ⟨start+j,hlt⟩)).2 = _
  rw [e.point_priorPoints initialLink proof H later hl ⟨start+j,by omega⟩]
  exact (e.point_answersWith initialLink proof H current (start+j) hc (by omega) fallback).symm

end AnswerTransfer

variable {g : Standalone.Geometry} {F' Auth Key Base C B : Type}
variable [Field B] [Fintype B] [DecidableEq B] [Algebra (ZMod 2) B] [Fintype C]
local notation "Point" => Input g.roles Key (Base × ProtocolWrites.Fresh g F') Digest (Body g F' Auth)

theorem binaryView_from_late
    (e : Replay.Encoding g F' Auth Key (Base × ProtocolWrites.Fresh g F') C)
    (s : Standalone.ApplicationSetup.BinaryPublic B) (capacity : ℕ)
    (shape : FrontendSchedule.Plan B s.circuit)
    (decode : C → ℕ → B) (nonzero : C → Linear.TerminalSampling.Nonzero B)
    (decoder : FrontendReplay.Decoder capacity decode nonzero)
    (hcapacity : shape.capacity ≤ capacity)
    (field : F' → B) (fallback : C)
    (initialLink : Digest) (proof : Replay.Output g F' Auth) (H : Point → Digest × C)
    (current later : ℕ) (hc : current ≤ g.roles.length) (hl : later ≤ g.roles.length)
    (hstart : g.binaryStart ≤ current) (hcl : current ≤ later)
    (hfit : g.binaryStart+FrontendReplay.slots s.circuit ≤ g.roles.length)
    (payload : Layered.Replay.Payload s.circuit)
    (hparsed : Current.ApplicationPrefix.Messages.read s.circuit
      (ApplicationPrefix.wire ((e.chain initialLink).point proof H later) field g.binaryStart) = some payload) :
    ∃ early, readBinaryView s capacity shape decode nonzero decoder hcapacity field fallback
        ((e.chain initialLink).point proof H current)
        (((e.chain initialLink).point proof H current).priorAnswers H) =
          some (binaryViewOfPayload s shape capacity decode nonzero decoder hcapacity fallback early) ∧
      ∀ role, FrontendReplay.queryIndex s.circuit role 0 ≤ current-g.binaryStart →
        Layered.Replay.layerMessage s.circuit early role =
          Layered.Replay.layerMessage s.circuit payload role := by
  obtain ⟨early,hearly,hmessages⟩ := partial_from_late e field s.circuit
    initialLink proof H current later g.binaryStart hc hl hstart hcl hfit payload hparsed
  have hrank := (e.chain initialLink).point_rank proof H hc
  change Input.rank _ = current at hrank
  refine ⟨early,?_,hmessages⟩
  simp only [readBinaryView,hrank,if_pos hstart,hearly,Option.map_some]

end LfzkV2.Standalone.ApplicationViews
