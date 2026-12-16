import LfzkV2.Standalone.RuntimeAdaptiveViews

/-! Query-local application charging of the standalone proof for adaptively
chosen public bits (`Current.RuntimeAdaptiveCharges` for one field). Every
reader sees the current preimage and strict earlier answers. Neither an
adversary's future request nor a union of fixed-public events is used. -/
noncomputable section
namespace LfzkV2.Standalone.RuntimeAdaptiveCharges
open LfzkV2.Current
open Standalone.ApplicationSetup Standalone.ApplicationViews Standalone.ApplicationOracle
open Standalone.ApplicationCharging Current.ApplicationCharging
open Current.Application (FieldBackend)
open Current.ApplicationOracle (PackingData)
open Finset RecursivePolygero SumcheckV2
open scoped Classical

variable {g : Standalone.Geometry} {F' Base Key C B : Type}
variable [Field B] [Fintype B] [DecidableEq B] [Algebra (ZMod 2) B] [Fintype C]
variable (binary : BinaryPublic B)
local notation "Point" => RuntimeVerifier.Point (g := g) (F' := F') (Base := Base) (Key := Key)
local notation "Candidate" => WitnessSelection.Candidate B binary.Original

/-- The two concrete prefix readers have common private coordinates and one
query domain. The parsed frontend carries its checked public shape and
samplers; malformed or unavailable prefixes remain `none`. -/
structure Readers where
  binaryRead : (point : Point) → (Fin point.rank → C) →
    Option (FrontendView B binary.Pad Candidate Point C)
  packingRead : (point : Point) → (Fin point.rank → C) →
    Option (PackingData (ZMod 2) B (Fin binary.degree) (Fin binary.words) binary.Slot Candidate)

variable {Salt Oracle : Type} {k s n t : ℕ}
variable {binary : BinaryPublic B}
variable {P : FieldBackend B k s n t}
variable {cfg : RuntimeVerifier.Public (g := g) binary P (F' := F')
  (Base := Base) (Key := Key) (C := C) (Salt := Salt)}
variable (S : RuntimeSource.Source (g := g) (F' := F') (Base := Base) (Key := Key) (C := C) binary
  (Oracle := Oracle))
variable (laws : RuntimeSource.SamplerLaws binary P cfg S)
variable (readers : Readers (g := g) (F' := F') (Base := Base) (Key := Key) (C := C) binary)

/-- Each oracle point has one protocol role. In particular, fragments do not
produce extra independent charges at the same boundary. -/
def roleCharge (role : Role) (point : Point) (H : Point → Digest × C) (answer : Digest × C) : ℚ :=
  match role with
  | .fingerprint => indicator (S.selection point H answer.2)
  | .inputAssertions .binary .. | .assertions .binary .. | .sumcheck .binary .. |
      .terminal .binary .. | .combine .binary .. => frontendCharge S readers.binaryRead point H answer
  | .packing => indicator (packingBad S readers.packingRead laws.packingDecoder point H answer.2)
  | _ => 0

def single (point : Point) (H : Point → Digest × C) (answer : Digest × C) : ℚ :=
  match point.role with
  | some role => roleCharge S laws readers role point H answer
  | none => 0

def budget (L : ℕ) (point : Point) : ℚ :=
  match point.role with
  | some role => Standalone.ApplicationCharging.roundBudget B L role
  | none => 0

theorem roleCharge_nonneg (role : Role) (point : Point) (H : Point → Digest × C)
    (answer : Digest × C) : 0 ≤ roleCharge S laws readers role point H answer := by
  have hi (P : Prop) : 0 ≤ indicator P := by unfold indicator; split_ifs <;> norm_num
  cases role with
  | fingerprint | packing => exact hi _
  | inputAssertions side | assertions side | sumcheck side | terminal side | combine side =>
      cases side
      · exact hi _
      · exact le_rfl
  | rowBatching | conversion | batching | opening => exact le_rfl

theorem single_nonneg (point : Point) (H : Point → Digest × C) (answer : Digest × C) :
    0 ≤ single S laws readers point H answer := by
  unfold single
  cases point.role with
  | none => exact le_rfl
  | some role => exact roleCharge_nonneg S laws readers role point H answer

theorem roleCharge_off (role : Role) (point : Point) (H H' : Point → Digest × C)
    (h : Bcs.TotalOracle.AgreeOff point H H') (answer : Digest × C) :
    roleCharge S laws readers role point H answer = roleCharge S laws readers role point H' answer := by
  have hb := propext (S.selection_off point H H' h answer.2)
  have hbf := frontendCharge_off S readers.binaryRead point H H' h answer
  have hp := propext (packetBad_off S readers.packingRead
    (fun packet w a => packet.bad w (laws.packingDecoder.decode a)) point H H' h answer.2)
  cases role with
  | fingerprint => simp only [roleCharge,hb]
  | inputAssertions side | assertions side | sumcheck side | terminal side | combine side =>
      cases side
      · exact hbf
      · rfl
  | packing => simp only [roleCharge,packingBad,hp]
  | rowBatching | conversion | batching | opening => rfl

theorem single_off (point : Point) (H H' : Point → Digest × C)
    (h : Bcs.TotalOracle.AgreeOff point H H') (answer : Digest × C) :
    single S laws readers point H answer = single S laws readers point H' answer := by
  unfold single
  cases point.role with
  | none => rfl
  | some role => exact roleCharge_off S laws readers role point H H' h answer

section Counts
variable {L : ℕ}
variable (listBound : ∀ (point : RuntimeVerifier.Point (g := g) (F' := F') (Base := Base) (Key := Key)) H,
  (S.lists point.context (S.oracle H point.context)).card ≤ L)
include listBound

theorem roleCharge_sum (role : Role) (point : Point) (H : Point → Digest × C) :
    (∑ answer, roleCharge S laws readers role point H answer) ≤
      Fintype.card (Digest × C) * Standalone.ApplicationCharging.roundBudget B L role := by
  have hbcount := (S.selection_card_mul_le laws.selectionDecoder
    laws.selection_agrees point H).trans (Nat.mul_le_mul_right (Fintype.card C)
      (Nat.choose_le_choose 2 (listBound point H)))
  have hb := indicator_link_sum_le (Link := Digest) (S.selection point H)
    (L.choose 2) (Fintype.card B^2) (by positivity) hbcount
  have hbf := frontendCharge_sum S readers.binaryRead point H
  have hpack := indicator_link_sum_le (Link := Digest) (packingBad S readers.packingRead laws.packingDecoder point H)
    1 (Fintype.card B) Fintype.card_pos
    (by simpa only [one_mul] using packingBad_card_mul_le S readers.packingRead laws.packingDecoder point H)
  cases role with
  | fingerprint =>
      simp only [roleCharge,Standalone.ApplicationCharging.roundBudget]
      exact hb.trans_eq (by push_cast; ring)
  | inputAssertions side entries => cases side with
      | binary => simpa only [roleCharge,Standalone.ApplicationCharging.roundBudget] using hbf
      | prime => simp only [roleCharge,Standalone.ApplicationCharging.roundBudget,sum_const_zero,mul_zero,le_refl]
  | assertions side stage entries fragments => cases side with
      | binary => simpa only [roleCharge,Standalone.ApplicationCharging.roundBudget] using hbf
      | prime => simp only [roleCharge,Standalone.ApplicationCharging.roundBudget,sum_const_zero,mul_zero,le_refl]
  | sumcheck side stage index => cases side with
      | binary => simpa only [roleCharge,Standalone.ApplicationCharging.roundBudget] using hbf
      | prime => simp only [roleCharge,Standalone.ApplicationCharging.roundBudget,sum_const_zero,mul_zero,le_refl]
  | terminal side stage => cases side with
      | binary => simpa only [roleCharge,Standalone.ApplicationCharging.roundBudget] using hbf
      | prime => simp only [roleCharge,Standalone.ApplicationCharging.roundBudget,sum_const_zero,mul_zero,le_refl]
  | combine side stage entries fragments last => cases side with
      | binary => simpa only [roleCharge,Standalone.ApplicationCharging.roundBudget] using hbf
      | prime => simp only [roleCharge,Standalone.ApplicationCharging.roundBudget,sum_const_zero,mul_zero,le_refl]
  | packing => exact hpack
  | rowBatching | conversion | batching | opening =>
      simp only [roleCharge,Standalone.ApplicationCharging.roundBudget,sum_const_zero,mul_zero,le_refl]

theorem single_sum (point : Point) (H : Point → Digest × C) :
    (∑ answer, single S laws readers point H answer) ≤ Fintype.card (Digest × C)*budget (B := B) L point := by
  unfold single budget
  cases point.role with
  | none => simp only [sum_const_zero,mul_zero,le_refl]
  | some role => exact roleCharge_sum S laws readers listBound role point H

end Counts

/-- The runtime's two optional readers are constructed directly from the
bound public-bit parser and the fixed public frontend plan. -/
def concreteReaders (hashPublic : Key → Option (Fin binary.nPublic → Bool))
    (binaryPlan : FrontendSchedule.Plan B binary.circuit)
    (binaryFits : binaryPlan.capacity ≤ laws.binaryCapacity) :
    Readers (g := g) (F' := F') (Base := Base) (Key := Key) (C := C) binary where
  binaryRead := RuntimeAdaptiveViews.readBinaryView binary P cfg S laws hashPublic binaryPlan binaryFits
  packingRead := RuntimeAdaptiveViews.readPacking binary P cfg hashPublic

end LfzkV2.Standalone.RuntimeAdaptiveCharges
