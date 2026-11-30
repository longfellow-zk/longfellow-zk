import LfzkV2.Current.StrandLocalCharges
import LfzkV2.Standalone.RuntimeAdaptiveCharges
import LfzkV2.Standalone.IdealRuntime
import LfzkV2.Standalone.StrandRoleSampling

/-! The one-field part of `Current.StrandLocalCharges`: every standalone
application role reads only its physical factor, so resetting the rest of
the ideal answer preserves its charge. The sample-locality lemmas
(`current_samples`, `badAt_eq_of_samples`) are reused. -/
noncomputable section
namespace LfzkV2.Standalone.StrandLocalCharges
open LfzkV2.Current
open Current.StrandLocalCharges (current_samples badAt_eq_of_samples)
open Current.Application (FieldBackend)
open Layered.Replay FrontendReplay
open scoped Classical

section Samples
variable {F : Type}

theorem binary_located {g : Standalone.Geometry} {F' Base Key : Type}
    {out input : ℕ} {circuit : Layered.Circuit F out input}
    (shape : FrontendSchedule.Plan F circuit) (geometry : shape.frontend = g.binary)
    (point : RuntimeVerifier.Point (g := g) (F' := F') (Base := Base) (Key := Key))
    (role : LayerRole circuit) (current : g.binaryStart+queryIndex circuit role 0 = point.rank) :
    point.role = some (shape.locatedRole .binary 0 (shape.frontend.opening .binary) role) := by
  let index : Fin (g.binary.roles .binary).length := ⟨queryIndex circuit role 0,by
    rw [← geometry]; exact (shape.roleIndex .binary role).isLt⟩
  have indexValue : index.val = queryIndex circuit role 0 := rfl
  have roleGet : (g.binary.roles .binary).get index =
      shape.locatedRole .binary 0 (shape.frontend.opening .binary) role := by
    have got := shape.frontend_role_get_queryIndex .binary role
    have roles : shape.frontend.roles .binary = g.binary.roles .binary := by rw [geometry]
    rw [roles] at got
    exact Option.some.inj ((List.getElem?_eq_getElem index.isLt).symm.trans got)
  cases point with
  | round i history block =>
      have same : i = g.binaryIndex index := by
        apply Fin.ext
        change i.val = g.binaryStart+index.val
        simpa only [Input.rank,indexValue] using current.symm
      subst i
      simp only [Input.role,g.binary_role_get,roleGet]
  | finalSeal history body =>
      have bound := (g.binaryIndex index).isLt
      change g.binaryStart+index.val < g.roles.length at bound
      simp only [Input.rank] at current
      omega

end Samples

section FrontendData
open Current.ApplicationCharging Standalone.ApplicationOracle
variable {roles : List Role} {Key Block Link Body C Oracle B IB F Pad : Type}
variable [Field B] [DecidableEq B] [Fintype IB] [Field F]

theorem frontend_data_answer
    (S : SelectionSource roles Key Block Link Body C Oracle B IB)
    (data : FrontendData F Pad (WitnessSelection.Candidate B IB) (Input roles Key Block Link Body) C)
    (shape : FrontendSchedule.Plan F data.circuit) (side : Side)
    (point : Input roles Key Block Link Body) (H : Input roles Key Block Link Body → Link × C)
    (left right : C)
    (located : ∀ role, data.start+queryIndex data.circuit role 0 = point.rank →
      point.role = some (shape.locatedRole side 0 (shape.frontend.opening side) role))
    (ordinary : ∀ physical, point.role = some physical →
      ∀ i < FrontendSchedule.coordinates physical, data.decode left i = data.decode right i)
    (terminal : ∀ physical, point.role = some physical → physical.domain = .terminal →
      data.nonzero left = data.nonzero right) :
    Standalone.ApplicationCharging.frontendBad data S point H left ↔
      Standalone.ApplicationCharging.frontendBad data S point H right := by
  unfold Standalone.ApplicationCharging.frontendBad SelectedFrontendOracle.bad
  apply and_congr_right
  intro _
  apply exists_congr
  intro witness
  apply and_congr_right
  intro _
  exact badAt_eq_of_samples data.decode data.nonzero data.circuit data.plan (data.payload point)
    _ _ _ _ _ (current_samples data.decode data.nonzero shape side point H data.start
      left right data.fallback located ordinary terminal)

end FrontendData

section Runtime
open Standalone.ApplicationSetup Standalone.ApplicationOracle Standalone.RuntimeAdaptiveCharges

variable {g : Standalone.Geometry} {F' Base Key B Salt Oracle : Type}
variable [Field B] [Fintype B] [DecidableEq B] [Algebra (ZMod 2) B]
variable {k s n t : ℕ}
variable (binary : BinaryPublic B)
variable (P : FieldBackend B k s n t)
variable (countBinary binaryCapacity : ℕ)
local notation "RawB" => IdealRuntime.RawBinary P countBinary
local notation "Answer" => IdealRuntime.Answer binary P countBinary binaryCapacity
local instance answerFintype : Fintype Answer := by
  dsimp only [IdealRuntime.Answer,IdealSamples.Answer]
  infer_instance
local notation "Point" => RuntimeVerifier.Point (g := g) (F' := F') (Base := Base) (Key := Key)
local notation "Candidate" => WitnessSelection.Candidate B binary.Original
local notation "factor" => StrandRoleSampling.factor B binary.Original RawB (Fin t ↪ Fin n) binaryCapacity
variable (cfg : RuntimeVerifier.Public (g := g) binary P (F' := F')
  (Base := Base) (Key := Key) (C := IdealRuntime.Answer binary P countBinary binaryCapacity) (Salt := Salt))
variable (S : RuntimeSource.Source (g := g) (F' := F') (Base := Base)
  (Key := Key) (C := IdealRuntime.Answer binary P countBinary binaryCapacity) binary (Oracle := Oracle))
variable (laws : RuntimeSource.SamplerLaws binary P
  (IdealRuntime.challengePublic (g := g) (F' := F') (Base := Base) (Key := Key) (Salt := Salt)
    binary P countBinary binaryCapacity cfg) S)
variable (readers : Readers (g := g) (F' := F') (Base := Base)
  (Key := Key) (C := IdealRuntime.Answer binary P countBinary binaryCapacity) binary)
local notation "publicCfg" => IdealRuntime.challengePublic (g := g) (F' := F')
  (Base := Base) (Key := Key) (Salt := Salt) binary P countBinary binaryCapacity cfg

private theorem fingerprint_charge_normalize
    (coins : ∀ a : Answer, S.coins a = a .fingerprints)
    (fallback answer : Answer) (point : Point) (H : Point → Digest × Answer) (link : Digest) :
    roleCharge S laws readers .fingerprint point H
      (link,StrandSampling.normalize (factor .fingerprints trivial) fallback answer) =
      roleCharge S laws readers .fingerprint point H (link,answer) := by
  have sample : S.coins (StrandSampling.normalize (factor .fingerprints trivial) fallback answer) =
      S.coins answer := by
    rw [coins,coins]
    exact StrandRoleSampling.normalize_component B binary.Original RawB (Fin t ↪ Fin n)
      binaryCapacity .fingerprints fallback answer
  simp only [roleCharge,SelectionSource.selection,sample]

private theorem binary_frontend_normalize
    (hashPublic : Key → Option (Fin binary.nPublic → Bool))
    (binaryPlan : FrontendSchedule.Plan B binary.circuit) (geometry : binaryPlan.frontend = g.binary)
    (capacity : binaryPlan.capacity ≤ laws.binaryCapacity)
    (physical : Role) (point : Point) (current : point.role = some physical)
    (side : frontendSide physical = some .binary)
    (fits : StrandRoleSampling.Fits binaryCapacity (StrandRoleSampling.roleKind binary.degree physical))
    (fallback answer : Answer) (H : Point → Digest × Answer) (link : Digest) :
    ApplicationViews.frontendCharge S
      (RuntimeAdaptiveViews.readBinaryView binary P publicCfg S laws hashPublic binaryPlan capacity)
      point H (link,StrandSampling.normalize
        (factor (StrandRoleSampling.roleKind binary.degree physical) fits) fallback answer) =
    ApplicationViews.frontendCharge S
      (RuntimeAdaptiveViews.readBinaryView binary P publicCfg S laws hashPublic binaryPlan capacity)
      point H (link,answer) := by
  unfold ApplicationViews.frontendCharge
  congr 1
  apply propext
  unfold ApplicationViews.frontendBad RuntimeAdaptiveViews.readBinaryView
  cases hp : RuntimeAdaptiveViews.publics binary hashPublic point with
  | none => rfl
  | some bits =>
      dsimp only [Bind.bind,Option.bind]
      unfold ApplicationViews.readBinaryView
      split_ifs with starts
      · cases hpayload : Current.ApplicationViews.PartialMessages.read
            (RuntimeAdaptive.binaryWithBits binary bits).circuit
            (ApplicationPrefix.wire point (publicCfg).binaryField g.binaryStart)
            (point.rank-g.binaryStart) with
        | none => rfl
        | some value =>
            dsimp only [Option.map,ApplicationViews.FrontendView.bad]
            refine frontend_data_answer S
              (ApplicationViews.binaryViewOfPayload (RuntimeAdaptive.binaryWithBits binary bits) binaryPlan
                laws.binaryCapacity (publicCfg).binaryDecode (publicCfg).binaryNonzero laws.binaryDecoder
                capacity (publicCfg).fallback value).data binaryPlan .binary point H _ _ ?_ ?_ ?_
            · exact binary_located binaryPlan geometry point
            · intro actual same i bound
              have eq := Option.some.inj (same.symm.trans current)
              subst actual
              exact StrandRoleSampling.normalize_binary_role_read B binary.Original RawB
                (Fin t ↪ Fin n) binaryCapacity binary.degree physical fits side fallback answer i bound
            · intro actual same domain
              have eq := Option.some.inj (same.symm.trans current)
              subst actual
              exact StrandRoleSampling.normalize_binary_role_nonzero B binary.Original RawB
                (Fin t ↪ Fin n) binaryCapacity binary.degree physical fits domain fallback answer
      · rfl

omit [Fintype B] in
private theorem packet_answer {Data : Type}
    (read : (point : Point) → (Fin point.rank → Answer) → Option Data)
    (bad : Data → Candidate → Answer → Prop) (point : Point) (H : Point → Digest × Answer)
    (left right : Answer) (same : ∀ data w, bad data w left ↔ bad data w right) :
    ApplicationViews.packetBad S read bad point H left ↔ ApplicationViews.packetBad S read bad point H right := by
  unfold ApplicationViews.packetBad SelectionSource.test
  apply exists_congr
  intro w
  apply and_congr_right
  intro _
  cases read point (point.priorAnswers H) with
  | none => rfl
  | some data => exact same data w

private theorem packing_charge_normalize (fits : binary.degree ≤ binaryCapacity)
    (fallback answer : Answer) (point : Point) (H : Point → Digest × Answer) (link : Digest) :
    roleCharge S laws readers .packing point H
      (link,StrandSampling.normalize (factor (.binary binary.degree) fits) fallback answer) =
      roleCharge S laws readers .packing point H (link,answer) := by
  have sample : laws.packingDecoder.decode
      (StrandSampling.normalize (factor (.binary binary.degree) fits) fallback answer) =
      laws.packingDecoder.decode answer := by
    funext i
    rw [laws.packing_agrees,laws.packing_agrees]
    exact StrandRoleSampling.normalize_binary_read B binary.Original RawB (Fin t ↪ Fin n)
      binaryCapacity binary.degree fits fallback answer i.val i.isLt
  change RecursivePolygero.indicator (ApplicationViews.packingBad S readers.packingRead laws.packingDecoder
    point H _) = RecursivePolygero.indicator (ApplicationViews.packingBad S readers.packingRead
      laws.packingDecoder point H answer)
  congr 1
  apply propext
  exact packet_answer binary P countBinary binaryCapacity S
    readers.packingRead (fun data w a => data.bad w (laws.packingDecoder.decode a)) point H _ _
    (fun _ _ => by rw [sample])

/-- Every actual application role reads only its physical factor. Resetting
the rest therefore preserves its existing charge for each explicit answer,
with the selected witness and strict-prefix oracle held fixed. -/
theorem application_role_normalize
    (hashPublic : Key → Option (Fin binary.nPublic → Bool))
    (binaryShape : FrontendSchedule.Plan B binary.circuit) (binaryGeometry : binaryShape.frontend = g.binary)
    (binaryFits : binaryShape.capacity ≤ laws.binaryCapacity)
    (coins : ∀ a : Answer, S.coins a = a .fingerprints)
    (role : Role) (point : Point) (current : point.role = some role)
    (fits : StrandRoleSampling.Fits binaryCapacity (StrandRoleSampling.roleKind binary.degree role))
    (fallback answer : Answer) (H : Point → Digest × Answer) (link : Digest) :
    let actual := concreteReaders S laws hashPublic binaryShape binaryFits
    roleCharge S laws actual role point H
      (link,StrandSampling.normalize
        (factor (StrandRoleSampling.roleKind binary.degree role) fits) fallback answer) =
      roleCharge S laws actual role point H (link,answer) := by
  dsimp only
  have hb := binary_frontend_normalize binary P countBinary binaryCapacity
    cfg S laws hashPublic binaryShape binaryGeometry binaryFits
  cases role with
  | fingerprint =>
      exact fingerprint_charge_normalize binary P countBinary binaryCapacity
        cfg S laws _ coins fallback answer point H link
  | inputAssertions side entries =>
      cases side with
      | binary => exact hb _ point current rfl fits fallback answer H link
      | prime => rfl
  | assertions side stage entries fragments =>
      cases side with
      | binary => exact hb _ point current rfl fits fallback answer H link
      | prime => rfl
  | sumcheck side stage round =>
      cases side with
      | binary => exact hb _ point current rfl fits fallback answer H link
      | prime => rfl
  | terminal side stage =>
      cases side with
      | binary => exact hb _ point current rfl fits fallback answer H link
      | prime => rfl
  | combine side stage entries fragments last =>
      cases side with
      | binary => exact hb _ point current rfl fits fallback answer H link
      | prime => rfl
  | packing =>
      exact packing_charge_normalize binary P countBinary binaryCapacity
        cfg S laws _ fits fallback answer point H link
  | rowBatching | conversion | batching | opening => rfl

end Runtime
end LfzkV2.Standalone.StrandLocalCharges
