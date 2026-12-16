import LfzkV2.Standalone.StrandLocalCharges
import LfzkV2.Standalone.Soundness.RuntimeCharges

/-! The physical joint-backend blocks retain exactly the coordinates read by
the actual batching and opening decoders. Normalizing unused ideal factors
preserves the one-answer charges and the linked two-answer event, including
its parent-link check. The existing joint Hahn count is reused unchanged. -/
noncomputable section
namespace LfzkV2.Standalone.StrandBackendCharges
open LfzkV2.Current
open Current.Application (FieldBackend FieldBackend.participant FieldBackend.indexed)
open Standalone.Application Standalone.ApplicationSetup Standalone.ApplicationOracle RecursivePolygero ProfileAnalysis Finset
open scoped Classical

variable {g : Standalone.Geometry} {F' : Type} {Base Key B Salt : Type}
variable [Field B] [Fintype B] [DecidableEq B] [Algebra (ZMod 2) B]
variable {k s n t : ℕ}
variable (binary : BinaryPublic B)
variable (P : FieldBackend B k s n t)
variable (countBinary binaryCapacity : ℕ)
local notation "RawB" => IdealRuntime.RawBinary P countBinary
local notation "Answer" => IdealRuntime.Answer binary P countBinary binaryCapacity
local notation "Point" => RuntimeVerifier.Point (g := g) (F' := F') (Base := Base) (Key := Key)
local notation "Parent" => BackendQueries.Parent g.roles Key
  (RuntimeVerifier.Block (g := g) (F' := F') (Base := Base)) Digest g.batchingIndex
local notation "First" => FieldBackend.participant (FieldBackend.indexed P countBinary)
local notation "factor" => StrandRoleSampling.factor B binary.Original RawB
  (Fin t ↪ Fin n) binaryCapacity

local instance answerFintype : Fintype Answer := by
  dsimp only [IdealRuntime.Answer,IdealSamples.Answer]
  infer_instance

variable (cfg : RuntimeVerifier.Public (g := g) binary P (F' := F') (Base := Base) (Key := Key)
  (C := IdealRuntime.Answer binary P countBinary binaryCapacity) (Salt := Salt))
local notation "publicCfg" => IdealRuntime.challengePublic (g := g) (F' := F') (Base := Base) (Key := Key) (Salt := Salt)
  binary P countBinary binaryCapacity cfg
local notation "draw" => IdealRuntime.draw binary P countBinary binaryCapacity cfg
local notation "coin" => RuntimeVerifier.batchingDecoder binary P publicCfg draw
local notation "query" => RuntimeVerifier.queryDecoder binary P publicCfg
local notation "encode" => RuntimeVerifier.encodeResponses binary P publicCfg

theorem batching_decode_normalize (fallback answer : Answer) :
    coin (StrandSampling.normalize (factor .batching trivial) fallback answer) = coin answer := by
  unfold RuntimeVerifier.batchingDecoder
  apply congrArg
  exact StrandRoleSampling.normalize_component B binary.Original RawB (Fin t ↪ Fin n)
    binaryCapacity .batching fallback answer

omit [DecidableEq B] in
theorem opening_decode_normalize (fallback answer : Answer) :
    query (StrandSampling.normalize (factor .opening trivial) fallback answer) = query answer := by
  apply congrArg OrderedOpening.query
  exact StrandRoleSampling.normalize_component B binary.Original RawB (Fin t ↪ Fin n)
    binaryCapacity .opening fallback answer

variable (derive : BackendQueries.Parent g.roles Key
  (RuntimeVerifier.Block (g := g) (F' := F') (Base := Base)) Digest g.batchingIndex →
  (Fin g.batchingIndex.val → IdealRuntime.Answer binary P countBinary binaryCapacity) →
  JointResponse.Statement (P.indexed countBinary).participant)
variable (cutOracle : (RuntimeVerifier.Point (g := g) (F' := F')
  (Base := Base) (Key := Key) → Digest ×
    IdealRuntime.Answer binary P countBinary binaryCapacity) →
  Key → JointResponse.Oracle (P.indexed countBinary).participant)
variable (cutoff : ℕ) (epsilon : ℚ)

/-- A canonical backend preimage determines which physical factor is used.
The statement and commitment cut remain fixed while its answer varies. -/
theorem single_normalize (role : Role) (point : Point) (current : point.role = some role)
    (fits : StrandRoleSampling.Fits binaryCapacity
      (StrandRoleSampling.roleKind binary.degree role))
    (fallback answer : Answer) (H : Point → Digest × Answer) (link : Digest) :
    BackendOracle.single First g.batchingIndex_next encode derive cutOracle coin query cutoff epsilon
      point H (link,StrandSampling.normalize
        (factor (StrandRoleSampling.roleKind binary.degree role) fits) fallback answer) =
    BackendOracle.single First g.batchingIndex_next encode derive cutOracle coin query cutoff epsilon
      point H (link,answer) := by
  unfold BackendOracle.single
  cases parent : BackendOracle.parentOf (i := g.batchingIndex) point with
  | some p =>
      have actual : point.role = some .batching := by
        rw [← BackendOracle.parentOf_spec parent]
        simp only [BackendQueries.Parent.point,Input.role,g.get_batchingIndex]
      have sameRole := Option.some.inj (current.symm.trans actual)
      subst role
      dsimp only
      unfold BackendFS.rank
      apply congrArg
      exact batching_decode_normalize binary P countBinary binaryCapacity cfg
        fallback answer
  | none =>
      cases child : BackendOracle.childOf First g.batchingIndex_next encode point with
      | none => rfl
      | some p =>
          have actual : point.role = some .opening := by
            rw [← BackendOracle.childOf_spec First g.batchingIndex_next encode
              (RuntimeVerifier.encodeResponses_injective binary P publicCfg) child]
            change some (g.roles.get ⟨g.batchingIndex.val+1,g.batchingIndex_next⟩) = some .opening
            have index : (⟨g.batchingIndex.val+1,g.batchingIndex_next⟩ : Fin g.roles.length) = g.openingIndex := by
              apply Fin.ext
              exact g.openingIndex_val.symm
            rw [index,g.get_openingIndex]
          have sameRole := Option.some.inj (current.symm.trans actual)
          subst role
          dsimp only
          unfold BackendFS.opening
          apply congrArg
          exact opening_decode_normalize binary P countBinary binaryCapacity cfg
            fallback answer

/-- The two participant responses share one linked batching/opening event.
Normalization leaves the first digest intact, so it cannot introduce an
extra factor from possible parent links. -/
theorem high_normalize (parent : Parent) (response : Digest × JointResponse.Response First)
    (H : Point → Digest × Answer) (fallback : Answer) (first second : Digest × Answer) :
    BackendFS.high First derive cutOracle coin query epsilon parent response H
      (first.1,StrandSampling.normalize (factor .batching trivial) fallback first.2)
      (second.1,StrandSampling.normalize (factor .opening trivial) fallback second.2) =
    BackendFS.high First derive cutOracle coin query epsilon parent response H first second := by
  unfold BackendFS.high
  rw [batching_decode_normalize binary P countBinary binaryCapacity cfg,
    opening_decode_normalize binary P countBinary binaryCapacity cfg]

private def coinSampler : BalancedDecoder Answer (JointResponse.Coin First) :=
  BackendChallenges.decoder P countBinary
    (RuntimeVerifier.rowPositive binary P publicCfg)
    (IdealRuntime.rawSampler binary P countBinary binaryCapacity cfg)

private theorem coinSampler_decode :
    (coinSampler binary P countBinary binaryCapacity cfg).decode = coin := rfl

section Runtime
variable (S : RuntimeSource.Source (g := g) (F' := F') (Base := Base)
  (Key := Key) (C := IdealRuntime.Answer binary P countBinary binaryCapacity)
  binary (Oracle := JointResponse.Oracle (P.indexed countBinary).participant))
variable (laws : RuntimeSource.SamplerLaws binary P
  (IdealRuntime.challengePublic (g := g) (F' := F') (Base := Base) (Key := Key) (Salt := Salt)
    binary P countBinary binaryCapacity cfg) S)
variable (hashPublic : Key → Option (Fin binary.nPublic → Bool))
variable (binaryShape : FrontendSchedule.Plan B binary.circuit) (binaryGeometry : binaryShape.frontend = g.binary)
variable (binaryFits : binaryShape.capacity ≤ laws.binaryCapacity)
variable (coins : ∀ a : IdealRuntime.Answer binary P countBinary binaryCapacity,
  S.coins a = a .fingerprints)
local notation "readers" => RuntimeAdaptiveCharges.concreteReaders S laws hashPublic
  binaryShape binaryFits

include binaryGeometry coins in
/-- The actual runtime's application and backend contributions share the
same normalized explicit answer. Their existing sum is preserved exactly. -/
theorem runtime_single_normalize
    (role : Role) (point : Point) (current : point.role = some role)
    (fits : StrandRoleSampling.Fits binaryCapacity
      (StrandRoleSampling.roleKind binary.degree role))
    (fallback answer : Answer) (H : Point → Digest × Answer) (link : Digest) :
    Soundness.RuntimeCharges.single laws readers encode derive coin query cutoff epsilon point H
      (link,StrandSampling.normalize
        (factor (StrandRoleSampling.roleKind binary.degree role) fits) fallback answer) =
    Soundness.RuntimeCharges.single laws readers encode derive coin query cutoff epsilon point H (link,answer) := by
  unfold Soundness.RuntimeCharges.single RuntimeAdaptiveCharges.single
  rw [current]
  exact congrArg₂ (·+·)
    (StrandLocalCharges.application_role_normalize binary P countBinary binaryCapacity
      cfg S laws hashPublic binaryShape binaryGeometry binaryFits
      coins role point current fits fallback answer H link)
    (single_normalize binary P countBinary binaryCapacity
      cfg derive S.oracle cutoff epsilon role point current fits fallback answer H link)

variable (L : ℕ)
variable (listBound : ∀ (point : RuntimeVerifier.Point (g := g) (F' := F') (Base := Base) (Key := Key)) H,
  (S.lists point.context (S.oracle H point.context)).card ≤ L)

include binaryGeometry coins listBound in
/-- The existing shared-role budget applies to the physical factor. There
is no sum of independent application/backend query bounds. -/
theorem runtime_single_sum
    (pc : ProfileParameters (First).backend) (nonnegative : 0 ≤ epsilon)
    (role : Role) (point : Point) (current : point.role = some role)
    (fits : StrandRoleSampling.Fits binaryCapacity
      (StrandRoleSampling.roleKind binary.degree role))
    (fallback : Answer) (H : Point → Digest × Answer) :
    (∑ answer : Digest × Answer,
      Soundness.RuntimeCharges.single laws readers encode derive coin query cutoff epsilon point H
        (answer.1,StrandSampling.normalize
          (factor (StrandRoleSampling.roleKind binary.degree role) fits) fallback answer.2)) ≤
      Fintype.card (Digest × Answer)*Soundness.RuntimeCharges.budget (L := L) encode cutoff epsilon pc point := by
  simp_rw [runtime_single_normalize binary P countBinary binaryCapacity
    cfg derive cutoff epsilon S laws hashPublic binaryShape binaryGeometry binaryFits coins role point current fits fallback]
  exact Soundness.RuntimeCharges.single_sum laws readers encode derive coin query cutoff epsilon listBound
    (coinSampler binary P countBinary binaryCapacity cfg)
    (IdealRuntime.querySampler binary P countBinary binaryCapacity)
    (coinSampler_decode binary P countBinary binaryCapacity cfg)
    (IdealRuntime.querySampler_decode binary P countBinary binaryCapacity cfg)
    pc nonnegative point H

/-- The complete response pair is counted jointly. Normalization preserves
the original Hahn budget and its single parent-link test. -/
theorem runtime_pair_sum [Nonempty (IdealRuntime.Answer binary P countBinary binaryCapacity)]
    (pc : HahnSystemCertificate (First).backend) (threshold : pc.threshold ≤ epsilon)
    (active : CodingTheory.UniformFamilyBound n pc.columnCutoff (k+2*s-1) pc.listBound)
    (bound : pc.listBound ≤ Nat.card (First).Carrier)
    (parent : Parent) (H : Point → Digest × Answer) (fallback : Answer) :
    (∑ response, ∑ first : Digest × Answer, ∑ second : Digest × Answer,
      Soundness.RuntimeCharges.pair (S := S) derive coin query epsilon parent response H
        (first.1,StrandSampling.normalize (factor .batching trivial) fallback first.2)
        (second.1,StrandSampling.normalize (factor .opening trivial) fallback second.2)) ≤
      (Fintype.card (Digest × Answer) : ℚ)^2*JointResponse.activeHighBudget First pc := by
  change (∑ response, ∑ first : Digest × Answer, ∑ second : Digest × Answer,
    BackendFS.high First derive S.oracle coin query epsilon parent response H
      (first.1,StrandSampling.normalize (factor .batching trivial) fallback first.2)
      (second.1,StrandSampling.normalize (factor .opening trivial) fallback second.2)) ≤ _
  simp_rw [high_normalize binary P countBinary binaryCapacity
    cfg derive S.oracle epsilon parent _ H fallback]
  exact Soundness.RuntimeCharges.pair_sum (binary := binary) (P := P)
    (cfg := publicCfg) (S := S) derive coin query epsilon
    (coinSampler binary P countBinary binaryCapacity cfg)
    (IdealRuntime.querySampler binary P countBinary binaryCapacity)
    (coinSampler_decode binary P countBinary binaryCapacity cfg)
    (IdealRuntime.querySampler_decode binary P countBinary binaryCapacity cfg)
    pc threshold active bound parent H

end Runtime
end LfzkV2.Standalone.StrandBackendCharges
