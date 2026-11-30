import LfzkV2.Current.ApplicationViews
import LfzkV2.Standalone.ApplicationPrefix
import LfzkV2.Standalone.ApplicationCharging

/-! Query-local application views of the standalone protocol (`Current.ApplicationViews` for one field). A frontend view carries only the circuit,
its public pad plan, bound message prefix and ideal samplers; it requires no
whole application System, full-proof replay or compiled-row certificate.
Unavailable packets are rejected and contribute zero local charge. -/
noncomputable section
namespace LfzkV2.Standalone.ApplicationViews
open LfzkV2.Current
open Current.ApplicationCharging (FrontendData indicator_link_sum_le)
open Current.ApplicationOracle (PackingData)
open Standalone.ApplicationOracle RecursivePolygero Counting
open SumcheckV2 Finset
open scoped Classical

/-- Local frontend data with its public shape/sampling checks. Payload
getters may retain only the current prefix; no future proof or answer tape is
part of this record. -/
structure FrontendView (F Pad Witness Point C : Type) [Field F] [Fintype F] [DecidableEq F] [Fintype C] where
  data : FrontendData F Pad Witness Point C
  capacity : ℕ
  decoder : FrontendReplay.Decoder capacity data.decode data.nonzero
  coalesced : FrontendReplay.Coalesced data.circuit
  fits : FrontendReplay.Fits capacity data.circuit 0

section Frontend
variable {roles : List Role} {Key Block Link Body C Oracle B IB F Pad : Type}
variable [Field B] [DecidableEq B] [Fintype IB]
variable [Field F] [Fintype F] [DecidableEq F] [Fintype C]
variable (S : SelectionSource roles Key Block Link Body C Oracle B IB)

local notation "Point" => Input roles Key Block Link Body
local notation "View" => FrontendView F Pad (WitnessSelection.Candidate B IB) (Input roles Key Block Link Body) C

namespace FrontendView

def bad (view : View) (point : Point) (H : Point → Link × C) (answer : C) : Prop :=
  Standalone.ApplicationCharging.frontendBad view.data S point H answer

theorem bad_off (view : View) (point : Point) (H H' : Point → Link × C)
    (h : Bcs.TotalOracle.AgreeOff point H H') (answer : C) :
    view.bad S point H answer ↔ view.bad S point H' answer := by
  unfold bad Standalone.ApplicationCharging.frontendBad
  rw [SelectedFrontendOracle.bad_off S.lists S.coins S.responses S.oracle S.oracle_off
    view.data.circuit view.data.plan view.data.payload view.data.inputs view.data.pads view.data.decode
    view.data.nonzero view.data.start view.data.fallback point H H' h answer]

theorem bad_card_mul_le (view : View) (point : Point) (H : Point → Link × C) :
    (univ.filter (view.bad S point H)).card * (Fintype.card F-1) ≤ 2*Fintype.card C := by
  by_cases hs : view.data.start ≤ point.rank
  · simpa only [bad,Standalone.ApplicationCharging.frontendBad,hs,true_and] using
      SelectedFrontendOracle.bad_card_mul_le S.lists S.coins S.responses S.oracle
        view.data.circuit view.data.plan view.data.payload view.data.inputs view.data.pads
        view.data.decode view.data.nonzero view.decoder view.data.start view.data.fallback
        point H hs view.coalesced view.fits
  · simp [bad,Standalone.ApplicationCharging.frontendBad,hs]

/-- The frontend's last answer: one affine cancellation. -/
theorem bad_card_mul_le_last (view : View) (point : Point) (H : Point → Link × C)
    (hlast : point.rank+1 = view.data.start+FrontendReplay.slots view.data.circuit) :
    (univ.filter (view.bad S point H)).card * (Fintype.card F-1) ≤ Fintype.card C := by
  have hs : view.data.start ≤ point.rank := by
    have := FrontendReplay.slots_positive view.data.circuit
    omega
  have h := SelectedFrontendOracle.bad_card_mul_le_last S.lists S.coins S.responses S.oracle
    view.data.circuit view.data.plan view.data.payload view.data.inputs view.data.pads
    view.data.decode view.data.nonzero view.decoder view.data.start view.data.fallback
    point H hs view.coalesced view.fits (by omega)
  refine (Nat.mul_le_mul_left _ (Nat.sub_le _ _)).trans ?_
  simpa only [bad,Standalone.ApplicationCharging.frontendBad,hs,true_and] using h

end FrontendView

variable (read : (point : Input roles Key Block Link Body) → (Fin point.rank → C) →
  Option (FrontendView F Pad (WitnessSelection.Candidate B IB) (Input roles Key Block Link Body) C))

/-- A missing or malformed packet is a rejected branch, with no artificial
frontend execution used to fill its place. -/
def frontendBad (point : Point) (H : Point → Link × C) (answer : C) : Prop :=
  match read point (point.priorAnswers H) with
  | none => False
  | some view => view.bad S point H answer

def frontendCharge (point : Point) (H : Point → Link × C) (answer : Link × C) : ℚ :=
  indicator (frontendBad S read point H answer.2)

theorem frontendBad_off (point : Point) (H H' : Point → Link × C)
    (h : Bcs.TotalOracle.AgreeOff point H H') (answer : C) :
    frontendBad S read point H answer ↔ frontendBad S read point H' answer := by
  unfold frontendBad
  rw [point.priorAnswers_off h]
  cases read point (point.priorAnswers H') with
  | none => rfl
  | some view => exact view.bad_off S point H H' h answer

theorem frontendBad_card_mul_le (point : Point) (H : Point → Link × C) :
    (univ.filter (frontendBad S read point H)).card * (Fintype.card F-1) ≤ 2*Fintype.card C := by
  unfold frontendBad
  cases read point (point.priorAnswers H) with
  | none => simp
  | some view => exact view.bad_card_mul_le S point H

/-- The frontend's last answer, when every view read there ends at it. -/
theorem frontendBad_card_mul_le_last (point : Point) (H : Point → Link × C)
    (hlast : ∀ view, read point (point.priorAnswers H) = some view →
      point.rank+1 = view.data.start+FrontendReplay.slots view.data.circuit) :
    (univ.filter (frontendBad S read point H)).card * (Fintype.card F-1) ≤ Fintype.card C := by
  unfold frontendBad
  cases hr : read point (point.priorAnswers H) with
  | none => simp
  | some view => exact view.bad_card_mul_le_last S point H (hlast view hr)

theorem frontendCharge_off (point : Point) (H H' : Point → Link × C)
    (h : Bcs.TotalOracle.AgreeOff point H H') (answer : Link × C) :
    frontendCharge S read point H answer = frontendCharge S read point H' answer := by
  unfold frontendCharge
  rw [frontendBad_off S read point H H' h answer.2]

theorem frontendCharge_sum [Fintype Link] (point : Point) (H : Point → Link × C) :
    (∑ answer,frontendCharge S read point H answer) ≤
      Fintype.card (Link × C)*(2/((Fintype.card F-1 : ℕ) : ℚ)) := by
  exact indicator_link_sum_le (frontendBad S read point H) 2 (Fintype.card F-1)
    (Nat.sub_pos_of_lt Fintype.one_lt_card) (frontendBad_card_mul_le S read point H)

end Frontend

section OptionalPackets
variable {roles : List Role} {Key Block Link Body C Oracle B IB D : Type}
variable [Field B] [Fintype B] [DecidableEq B]
  [Fintype IB] [Fintype C]
variable (S : SelectionSource roles Key Block Link Body C Oracle B IB)
local notation "Point" => Input roles Key Block Link Body
local notation "Pair" => WitnessSelection.Candidate B IB

def optionBad (bad : D → Pair → C → Prop) : Option D → Pair → C → Prop
  | none,_,_ => False
  | some packet,w,answer => bad packet w answer

def packetBad (read : (point : Input roles Key Block Link Body) → (Fin point.rank → C) → Option D)
    (bad : D → Pair → C → Prop) := S.test read (optionBad bad)

omit [Fintype B] [Fintype C] in
theorem packetBad_off
    (read : (point : Input roles Key Block Link Body) → (Fin point.rank → C) → Option D)
    (bad : D → Pair → C → Prop) (point : Point) (H H' : Point → Link × C)
    (h : Bcs.TotalOracle.AgreeOff point H H') (answer : C) :
    packetBad S read bad point H answer ↔ packetBad S read bad point H' answer :=
  S.test_off read _ point H H' h answer

omit [Fintype B] in
theorem packetBad_card_mul_le
    (read : (point : Input roles Key Block Link Body) → (Fin point.rank → C) → Option D)
    (bad : D → Pair → C → Prop) (point : Point) (H : Point → Link × C)
    (numerator denominator : ℕ)
    (hlocal : ∀ packet w, (univ.filter (bad packet w)).card*denominator ≤ numerator*Fintype.card C) :
    (univ.filter (packetBad S read bad point H)).card*denominator ≤ numerator*Fintype.card C := by
  apply S.test_card_mul_le read (optionBad bad) point H numerator denominator
  intro packet w
  cases packet with
  | none => simp [optionBad]
  | some packet => exact hlocal packet w

def packingBad {KField F I J Slot : Type} [Field KField] [Fintype KField] [Field F] [Fintype F]
    [Algebra KField F] [Fintype I] [DecidableEq I] [Fintype J]
    (read : (point : Input roles Key Block Link Body) → (Fin point.rank → C) →
      Option (PackingData KField F I J Slot Pair)) (decoder : BalancedDecoder C (I → F)) :=
  packetBad S read (fun packet w answer => packet.bad w (decoder.decode answer))

omit [Fintype B] in
theorem packingBad_card_mul_le {KField F I J Slot : Type} [Field KField] [Fintype KField] [Field F] [Fintype F]
    [DecidableEq F] [Algebra KField F] [Fintype I] [DecidableEq I] [Fintype J]
    (read : (point : Input roles Key Block Link Body) → (Fin point.rank → C) →
      Option (PackingData KField F I J Slot Pair)) (decoder : BalancedDecoder C (I → F))
    (point : Point) (H : Point → Link × C) :
    (univ.filter (packingBad S read decoder point H)).card*Fintype.card F ≤ Fintype.card C := by
  simpa only [packingBad,one_mul] using packetBad_card_mul_le S read
    (fun packet w answer => packet.bad w (decoder.decode answer)) point H 1 (Fintype.card F)
    (fun packet w => by simpa only [one_mul] using packet.bad_card_mul_le w decoder)

end OptionalPackets

section Replay
variable {g : Standalone.Geometry} {F' Auth Key Base C : Type}
local notation "Point" => Replay.Point g F' Auth Key (Base × ProtocolWrites.Fresh g F')
variable (e : Replay.Encoding g F' Auth Key (Base × ProtocolWrites.Fresh g F') C)

/-- Earlier message reads agree at any two actual replay prefixes. -/
theorem wire_replay_eq {F : Type} (field : F' → F)
    (initialLink : Digest) (proof : Replay.Output g F' Auth) (H : Point → Digest × C)
    (n m start q : ℕ) (hn : n ≤ g.roles.length) (hm : m ≤ g.roles.length)
    (hq : start+q < g.roles.length) (hqn : start+q ≤ n) (hqm : start+q ≤ m) :
    ApplicationPrefix.wire ((e.chain initialLink).point proof H n) field start q =
      ApplicationPrefix.wire ((e.chain initialLink).point proof H m) field start q := by
  unfold ApplicationPrefix.wire
  rw [e.readAt_replay initialLink proof H n hn ⟨start+q,hq⟩ hqn,
    e.readAt_replay initialLink proof H m hm ⟨start+q,hq⟩ hqm]

/-- A late complete frontend and an earlier partial view expose identical
messages through the current round. -/
theorem partial_message_from_late {F : Type} [Field F] {out input : ℕ}
    (field : F' → F) (circuit : Layered.Circuit F out input)
    (initialLink : Digest) (proof : Replay.Output g F' Auth) (H : Point → Digest × C)
    (n m start : ℕ) (hn : n ≤ g.roles.length) (hm : m ≤ g.roles.length)
    (hstart : start ≤ n) (hnm : n ≤ m) (hfit : start+FrontendReplay.slots circuit ≤ g.roles.length)
    (early late : Layered.Replay.Payload circuit)
    (hearly : Current.ApplicationViews.PartialMessages.read circuit
      (ApplicationPrefix.wire ((e.chain initialLink).point proof H n) field start) (n-start) = some early)
    (hlate : Current.ApplicationPrefix.Messages.read circuit
      (ApplicationPrefix.wire ((e.chain initialLink).point proof H m) field start) = some late)
    (role : Layered.Replay.LayerRole circuit) (hrole : FrontendReplay.queryIndex circuit role 0 ≤ n-start) :
    Layered.Replay.layerMessage circuit early role = Layered.Replay.layerMessage circuit late role := by
  have he := Current.ApplicationViews.PartialMessages.message_eq circuit _ (n-start) early hearly role hrole
  have hl := Current.ApplicationPrefix.Messages.readFrom_agrees circuit _ 0 late hlate
  have hwire := wire_replay_eq e field initialLink proof H n m start
    (FrontendReplay.queryIndex circuit role 0) hn hm
    (by have h := FrontendReplay.queryIndex_lt circuit role 0; omega)
    (by omega) (by omega)
  have hx := FrontendTranscript.layerMessage_readFrom_congr circuit role
    (fun q => (ApplicationPrefix.wire ((e.chain initialLink).point proof H n) field start q).getD .empty)
    (fun q => (ApplicationPrefix.wire ((e.chain initialLink).point proof H m) field start q).getD .empty)
    0 (congrArg (fun x => x.getD .empty) hwire)
  exact he.trans (hx.trans (congrArg (fun p => Layered.Replay.layerMessage circuit p role) hl))

/-- Accepted complete messages guarantee that every earlier frontend view
parses; the witness and past-message equalities are derived here. -/
theorem partial_from_late {F : Type} [Field F] {out input : ℕ}
    (field : F' → F) (circuit : Layered.Circuit F out input)
    (initialLink : Digest) (proof : Replay.Output g F' Auth) (H : Point → Digest × C)
    (n m start : ℕ) (hn : n ≤ g.roles.length) (hm : m ≤ g.roles.length)
    (hstart : start ≤ n) (hnm : n ≤ m) (hfit : start+FrontendReplay.slots circuit ≤ g.roles.length)
    (late : Layered.Replay.Payload circuit)
    (hlate : Current.ApplicationPrefix.Messages.read circuit
      (ApplicationPrefix.wire ((e.chain initialLink).point proof H m) field start) = some late) :
    ∃ early, Current.ApplicationViews.PartialMessages.read circuit
        (ApplicationPrefix.wire ((e.chain initialLink).point proof H n) field start) (n-start) = some early ∧
      ∀ role, FrontendReplay.queryIndex circuit role 0 ≤ n-start →
        Layered.Replay.layerMessage circuit early role = Layered.Replay.layerMessage circuit late role := by
  obtain ⟨early,hearly⟩ := Current.ApplicationViews.PartialMessages.exists_of_late circuit _ _ (n-start) late hlate (by
    intro q hq hbound
    exact wire_replay_eq e field initialLink proof H n m start q hn hm (by omega) (by omega) (by omega))
  exact ⟨early,hearly,fun role hrole =>
    partial_message_from_late e field circuit initialLink proof H n m start hn hm hstart hnm hfit
      early late hearly hlate role hrole⟩

end Replay

section Concrete
open Standalone.ApplicationSetup WitnessSelection
variable {g : Standalone.Geometry} {F' Auth Key Base C B : Type}
variable [Field B] [Fintype B] [DecidableEq B] [Algebra (ZMod 2) B] [Fintype C]
local notation "Point" => Input g.roles Key (Base × ProtocolWrites.Fresh g F') Digest (Body g F' Auth)

def binaryValues (s : BinaryPublic B) (w : WitnessSelection.Candidate B s.Original) : s.Slot → B :=
  FingerprintRows.realize (CellLayout.selected s.cells) w

/-- The complete input array of the prepared frontend: public prefix and
decoded private cells, with an empty virtual suffix. -/
def inputs (s : BinaryPublic B) (values : s.Slot → B) : Cube s.input → B :=
  s.setup.packing.virtualInputs s.setup.inputIndex s.setup.virtualIndex s.setup.packedIndex
    s.setup.publicInputs s.setup.virtualInputs values

structure BinaryPacket (s : BinaryPublic B) (C : Type) where
  payload : Layered.Replay.Payload s.circuit
  answers : ℕ → C

namespace BinaryPacket
variable {s : BinaryPublic B}

def source (packet : BinaryPacket s C) (decode : C → ℕ → B)
    (nonzero : C → Linear.TerminalSampling.Nonzero B) :
    LfzkV2.Packed.Statement (ZMod 2) B (Fin s.degree) (Fin s.words) s.Slot :=
  let setup := s.setup
  let messages := FrontendReplay.read decode nonzero setup.circuit setup.plan packet.payload packet.answers
  let constraints := FrontendVerifier.constraints setup.circuit setup.plan packet.payload decode nonzero packet.answers
  setup.packing.withVirtualSource setup.packedIndex constraints.inputClaim setup.coordinate
    (setup.circuit.inputWeights messages 0) setup.inputIndex setup.virtualIndex setup.publicInputs
    setup.virtualInputs

end BinaryPacket

def readBinaryPacket (s : BinaryPublic B) (field : F' → B)
    (fallback : C) (point : Point) (past : Fin point.rank → C) : Option (BinaryPacket s C) :=
  if g.binaryStart+FrontendReplay.slots s.circuit ≤ point.rank then
    (Current.ApplicationPrefix.Messages.read s.circuit
      (ApplicationPrefix.wire point field g.binaryStart)).map fun payload =>
        ⟨payload,ApplicationPrefix.frontendTape point past fallback g.binaryStart (FrontendReplay.slots s.circuit)⟩
  else none

/-- U is bound before the packing challenge; neither the challenge delta nor
the later scalar A is read while preparing this one-query test. -/
def readPackingPacket (s : BinaryPublic B) (hdegree : g.packingDegree = s.degree) (field : F' → B)
    (decode : C → ℕ → B) (nonzero : C → Linear.TerminalSampling.Nonzero B)
    (fallback : C) (point : Point) (past : Fin point.rank → C) :
    Option (PackingData (ZMod 2) B (Fin s.degree) (Fin s.words) s.Slot (WitnessSelection.Candidate B s.Original)) := do
  let packet ← readBinaryPacket s field fallback point past
  let U ← point.readAt (ApplicationPrefix.packingIndex g) (fun block => block.2.packingU)
  some {
    source := packet.source decode nonzero
    values := binaryValues s
    U := fun i => field (U (Fin.cast hdegree.symm i)) }

omit [DecidableEq B] [Fintype C] in
/-- The entire packing source is fixed while varying this boundary's answer. -/
theorem readPackingPacket_off (s : BinaryPublic B) (hdegree : g.packingDegree = s.degree) (field : F' → B)
    (decode : C → ℕ → B) (nonzero : C → Linear.TerminalSampling.Nonzero B)
    (fallback : C) (point : Point) (H H' : Point → Digest × C)
    (h : Bcs.TotalOracle.AgreeOff point H H') :
    readPackingPacket s hdegree field decode nonzero fallback point (point.priorAnswers H) =
      readPackingPacket s hdegree field decode nonzero fallback point (point.priorAnswers H') := by
  rw [point.priorAnswers_off h]

def binaryViewOfPayload (s : BinaryPublic B)
    (shape : FrontendSchedule.Plan B s.circuit) (capacity : ℕ)
    (decode : C → ℕ → B) (nonzero : C → Linear.TerminalSampling.Nonzero B)
    (decoder : FrontendReplay.Decoder capacity decode nonzero) (hcapacity : shape.capacity ≤ capacity)
    (fallback : C) (payload : Layered.Replay.Payload s.circuit) :
    FrontendView B s.Pad (WitnessSelection.Candidate B s.Original) Point C where
  data := {
    out := s.out,input := s.input
    circuit := s.circuit,plan := s.padPlan
    payload := fun _ => payload
    inputs := fun w => inputs s (binaryValues s w)
    pads := fun w i => binaryValues s w (CellLayout.Binary.pad s.words s.degree s.pads i)
    decode := decode,nonzero := nonzero,start := g.binaryStart,fallback := fallback }
  capacity := capacity
  decoder := decoder
  coalesced := shape.coalesced
  fits := shape.fits_of_capacityFrom_le 0 capacity hcapacity

/-- The frontend has a local view even though its packing response is still
future; only its current message prefix is parsed. -/
def readBinaryView (s : BinaryPublic B) (capacity : ℕ) (shape : FrontendSchedule.Plan B s.circuit)
    (decode : C → ℕ → B) (nonzero : C → Linear.TerminalSampling.Nonzero B)
    (decoder : FrontendReplay.Decoder capacity decode nonzero) (hcapacity : shape.capacity ≤ capacity)
    (field : F' → B) (fallback : C) (point : Point) (_past : Fin point.rank → C) :
    Option (FrontendView B s.Pad (WitnessSelection.Candidate B s.Original) Point C) :=
  if g.binaryStart ≤ point.rank then
    (Current.ApplicationViews.PartialMessages.read s.circuit (ApplicationPrefix.wire point field g.binaryStart)
      (point.rank-g.binaryStart)).map fun payload =>
        binaryViewOfPayload s shape capacity decode nonzero decoder hcapacity fallback payload
  else none

end Concrete
end LfzkV2.Standalone.ApplicationViews
