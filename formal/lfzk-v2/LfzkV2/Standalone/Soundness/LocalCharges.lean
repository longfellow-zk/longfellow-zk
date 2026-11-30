import LfzkV2.Current.Soundness.LocalCharges
import Survival.CausalCharges
import LfzkV2.Standalone.StrandBackendCharges
import LfzkV2.Standalone.Soundness.CausalReaders
import LfzkV2.Current.StrandCut
import LfzkV2.Joint.Indexed
import LfzkV2.Current.ByteOracleTransport
import LfzkV2.Standalone.Soundness.FailureCover
import LfzkV2.Current.Soundness.Coordinates
import LfzkV2.Current.Soundness.RuntimeRoles
import Survival.StoppedCharges
import LfzkV2.Standalone.CertifiedProfile

/-! Local protocol charges on the tagged strand search. The commitment
oracle is extracted from that execution's first-context cut, then held fixed
while counting one current answer or the adjacent backend pair. Auxiliary
addresses remain in the execution but receive no algebraic charge. -/
noncomputable section
namespace LfzkV2.Standalone.Soundness.LocalCharges
open LfzkV2.Current
open Current.Application (FieldBackend FieldBackend.participant FieldBackend.indexed)
open Standalone.Application Standalone.ApplicationSetup Standalone.ApplicationOracle RecursivePolygero ProfileAnalysis Finset
open Merkle Merkle.Indexed Merkle.RandomOracle TranscriptV2 Bcs.TotalOracle
open scoped Classical

section Cut
open LfzkV2.Current.Soundness.LocalCharges (trace prefixTrace prefixTrace_eq_original trace_off)
variable {Logical Raw T Key C Out : Type} {valid : Logical → Prop}
variable (codec : ByteOracleTransport.Codec Logical (StrandSearch.Name Raw T) valid)
variable (key : Logical → Key) (context : T → Key)
variable {k s n t : ℕ} (binary : Joint.Participant k s n t)
variable {Salt Enc : Type}
variable (merkle : Codec Salt (Joint.Single.family binary).Leaf Digest Enc)
variable (dec : RoleDecoders merkle) (root : Key → Digest) (bytes : Raw → Enc)
variable [Inhabited (Joint.Single.family binary).Leaf]

def cutOracle {fuel : ℕ}
    (tree : Tree (Logical ⊕ StrandSearch.Name Raw T) (Digest × C) Out fuel)
    (H : (Logical ⊕ StrandSearch.Name Raw T) → Digest × C) (target : Key) : JointResponse.Oracle binary :=
  Joint.Single.oracleEquiv binary
    ((Joint.Single.family binary).indexedOracle dec (root target) ((trace codec key context tree H target).map fun entry => (bytes entry.1,entry.2)))

def prefixOracle (past : List ((Logical ⊕ StrandSearch.Name Raw T) × (Digest × C)))
    (target : Key) : JointResponse.Oracle binary :=
  Joint.Single.oracleEquiv binary
    ((Joint.Single.family binary).indexedOracle dec (root target)
      ((prefixTrace codec key context past target).map fun qa => (bytes qa.1,qa.2)))

/-- The direct state retains the same paired oracle over both F'. -/
theorem prefixOracle_eq_original {fuel : ℕ}
    (tree : Tree (Logical ⊕ StrandSearch.Name Raw T) (Digest × C) Out fuel)
    (H : (Logical ⊕ StrandSearch.Name Raw T) → Digest × C)
    (past rest : List ((Logical ⊕ StrandSearch.Name Raw T) × (Digest × C)))
    (point : Logical) (answer : Digest × C)
    (executed : (tree.run H).2 = past ++ (.inl point,answer)::rest) :
    prefixOracle codec key context binary merkle dec root bytes past (key point) =
      cutOracle codec key context binary merkle dec root bytes tree H (key point) := by
  unfold prefixOracle cutOracle
  rw [prefixTrace_eq_original codec key context tree H past rest point answer executed]

theorem cutOracle_off {fuel : ℕ}
    (tree : Tree (Logical ⊕ StrandSearch.Name Raw T) (Digest × C) Out fuel)
    (H H' : (Logical ⊕ StrandSearch.Name Raw T) → Digest × C) (point : Logical)
    (same : AgreeOff (.inl point) H H') :
    cutOracle codec key context binary merkle dec root bytes tree H (key point) =
      cutOracle codec key context binary merkle dec root bytes tree H' (key point) := by
  unfold cutOracle
  rw [trace_off codec key context tree H H' point same]

end Cut

section Runtime
variable (c : Standalone.CertifiedProfile)
variable {g : Standalone.Geometry} {F' : Type} {Base Key B Salt Raw Enc T Out : Type}
variable [Field B] [Fintype B] [DecidableEq B] [Algebra (ZMod 2) B]
variable (binary : BinaryPublic B)
variable (P : FieldBackend B c.k c.s c.n c.t)
variable (countBinary binaryCapacity : ℕ)
local notation "Answer" => IdealRuntime.Answer binary P countBinary binaryCapacity
local notation "Point" => RuntimeVerifier.Point (g := g) (F' := F') (Base := Base) (Key := Key)
local notation "Parent" => BackendQueries.Parent g.roles Key
  (RuntimeVerifier.Block (g := g) (F' := F') (Base := Base)) Digest g.batchingIndex
local notation "First" => FieldBackend.participant (FieldBackend.indexed P countBinary)
local notation "Name" => StrandSearch.Name Raw T
local notation "Tagged" => Point ⊕ StrandSearch.Name Raw T
local notation "Tuple" => JointResponse.Oracle First
local notation "Response" => Digest × JointResponse.Response First
local notation "factor" => StrandRoleSampling.factor B binary.Original
  (IdealRuntime.RawBinary P countBinary) (Fin c.t ↪ Fin c.n) binaryCapacity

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

variable (roleFits : ∀ i : Fin g.roles.length, StrandRoleSampling.Fits binaryCapacity
  (StrandRoleSampling.roleKind binary.degree (g.roles.get i)))

/-- The public role controls the physical block. The final seal has no
field-sampling role, so its unused ideal answer is left untouched. -/
def normalize (fallback answer : Answer) : Point → Answer
  | .round index _ _ => StrandSampling.normalize
      (factor (StrandRoleSampling.roleKind binary.degree (g.roles.get index)) (roleFits index))
      fallback answer
  | .finalSeal .. => answer

omit [Fintype B] [DecidableEq B] in
theorem normalize_role (fallback answer : Answer) (point : Point) (role : Role)
    (current : point.role = some role)
    (fits : StrandRoleSampling.Fits binaryCapacity
      (StrandRoleSampling.roleKind binary.degree role)) :
    normalize c binary P countBinary binaryCapacity roleFits fallback answer point =
      StrandSampling.normalize
        (factor (StrandRoleSampling.roleKind binary.degree role) fits) fallback answer := by
  cases point with
  | round index history block =>
      have same := Option.some.inj current
      subst role
      rfl
  | finalSeal history body => cases current

def logicalOracle (fallback : Answer) (H : Tagged → Digest × Answer) (point : Point) : Digest × Answer :=
  ((H (.inl point)).1,
    normalize c binary P countBinary binaryCapacity roleFits
      fallback (H (.inl point)).2 point)

omit [Fintype B] [DecidableEq B] in
theorem logicalOracle_off (fallback : Answer) (H H' : Tagged → Digest × Answer) (point : Point)
    (same : AgreeOff (.inl point) H H') :
    AgreeOff point
      (logicalOracle c binary P countBinary binaryCapacity roleFits fallback H)
      (logicalOracle c binary P countBinary binaryCapacity roleFits fallback H') := by
  intro other different
  have agree := same (.inl other) (fun equal => different (Sum.inl.inj equal))
  simp only [logicalOracle,agree]

variable (layout : Fin (binary.cells+2) ↪ (Fin P.backend.nw × Fin P.backend.q))
variable (degreeFits : binary.degree ≤ binaryCapacity)

/-- One tuple recovered from the current context is fixed throughout its
local count. This source uses the runtime's actual selected-cell maps and
fingerprint response parser. -/
def frozenSource (tuple : Tuple) :=
  RuntimeSource.source binary P publicCfg layout c.cutoff (fun _ _ => tuple)
    (fun _ _ _ _ => rfl)

def frozenLaws (tuple : Tuple) : RuntimeSource.SamplerLaws binary P publicCfg
    (frozenSource c binary P countBinary binaryCapacity cfg layout tuple) :=
  IdealRuntime.samplerLaws binary P countBinary binaryCapacity cfg
    (frozenSource c binary P countBinary binaryCapacity cfg layout tuple)
    (by rfl) degreeFits

variable (hashPublic : Key → Option (Fin binary.nPublic → Bool))
variable (binaryShape : FrontendSchedule.Plan B binary.circuit) (binaryGeometry : binaryShape.frontend = g.binary)
variable (binaryCapacityFits : binaryShape.capacity ≤ binaryCapacity)
local notation "source" => frozenSource c binary P countBinary binaryCapacity cfg layout
local notation "samplers" => frozenLaws c binary P countBinary binaryCapacity cfg layout
  degreeFits
local notation "derive" => RuntimeAdaptiveBackend.derive binary P publicCfg hashPublic

def readers (tuple : Tuple) :=
  RuntimeAdaptiveCharges.concreteReaders (source tuple) (samplers tuple) hashPublic
    binaryShape binaryCapacityFits

local notation "readersOf" => readers c binary P countBinary binaryCapacity cfg layout
  degreeFits hashPublic binaryShape binaryCapacityFits

def frozenSingle (tuple : Tuple) (point : Point) (H : Point → Digest × Answer) (answer : Digest × Answer) : ℚ :=
  Soundness.RuntimeCharges.single (samplers tuple) (readersOf tuple) encode derive coin query c.cutoff c.threshold point H answer

/-- Both the application and the low-response backend test use only the
strict ancestor tape once the original committed tuple is fixed. -/
theorem frozenSingle_prior (tuple : Tuple) (point : Point) (H H' : Point → Digest × Answer)
    (prior : point.priorAnswers H = point.priorAnswers H') (answer : Digest × Answer) :
    frozenSingle c binary P countBinary binaryCapacity cfg layout
      degreeFits hashPublic binaryShape binaryCapacityFits
      tuple point H answer =
    frozenSingle c binary P countBinary binaryCapacity cfg layout
      degreeFits hashPublic binaryShape binaryCapacityFits
      tuple point H' answer := by
  unfold frozenSingle Soundness.RuntimeCharges.single
  rw [RuntimeAdaptiveCharges.single_prior (source tuple) (samplers tuple) (readersOf tuple)
    point H H' prior rfl answer]
  apply congrArg (fun value => RuntimeAdaptiveCharges.single (source tuple) (samplers tuple)
    (readersOf tuple) point H' answer + value)
  exact BackendOracle.single_prior _ g.batchingIndex_next encode
    (RuntimeVerifier.encodeResponses_injective binary P publicCfg) derive (source tuple).oracle
    coin query c.cutoff c.threshold point H H' prior (fun _ => rfl) answer

def frozenPair (tuple : Tuple) (parent : Parent) (response : Response)
    (H : Point → Digest × Answer) (first second : Digest × Answer) : ℚ :=
  Soundness.RuntimeCharges.pair (S := source tuple) derive coin query c.threshold parent response H first second

include cfg in
private theorem binaryCard : Nat.card (First).Carrier = Adapter.Mdoc.binaryOrder := by
  change Nat.card B = Adapter.Mdoc.binaryOrder
  simpa only [Nat.card_eq_fintype_card] using cfg.card

def binaryParameters : HahnSystemCertificate (First).backend :=
  c.parameters (First).backend (First).columns (First).dimension (First).batching (First).openings
    (binaryCard c binary P countBinary binaryCapacity cfg)

local notation "pc" => binaryParameters c binary P countBinary binaryCapacity cfg
local notation "oneFrozen" => frozenSingle c binary P countBinary binaryCapacity cfg layout
  degreeFits hashPublic binaryShape binaryCapacityFits
local notation "twoFrozen" => frozenPair c binary P countBinary binaryCapacity cfg layout
  hashPublic

def singleBudget (point : Point) : ℚ :=
  Soundness.RuntimeCharges.budget (L := c.binaryList) encode c.cutoff c.threshold
    (pc).toProfileParameters point

def pairBudget : ℚ := JointResponse.activeHighBudget First (pc)

private theorem listBound (tuple : Tuple) (point : Point) (H : Point → Digest × Answer) :
    ((source tuple).lists point.context ((source tuple).oracle H point.context)).card ≤ c.binaryList :=
  c.binary_projected_card First tuple
    ((RuntimeSource.selectedParam binary P publicCfg layout c.cutoff).view point.context)

include binaryGeometry in
private theorem frozenSingle_mean (tuple : Tuple) (point : Point) (fallback : Answer) (H : Point → Digest × Answer) :
    (∑ answer : Digest × Answer, oneFrozen tuple point H
      (answer.1,normalize c binary P countBinary binaryCapacity roleFits
        fallback answer.2 point)) ≤
      Fintype.card (Digest × Answer)*singleBudget c binary P countBinary binaryCapacity cfg point := by
  have nonnegative : 0 ≤ c.threshold := by unfold CertifiedProfile.threshold ParameterBounds.tail; positivity
  cases point with
  | round index history block =>
      exact StrandBackendCharges.runtime_single_sum binary P countBinary binaryCapacity
        cfg derive c.cutoff c.threshold (source tuple) (samplers tuple) hashPublic
        binaryShape binaryGeometry binaryCapacityFits (fun _ => rfl)
        c.binaryList
        (listBound c binary P countBinary binaryCapacity cfg layout tuple)
        (pc).toProfileParameters nonnegative
        (g.roles.get index) (.round index history block) rfl (roleFits index) fallback H
  | finalSeal history body =>
      let rawSampler := IdealRuntime.rawSampler binary P countBinary binaryCapacity cfg
      let coinSampler := BackendChallenges.decoder P countBinary
        (RuntimeVerifier.rowPositive binary P publicCfg) rawSampler
      exact Soundness.RuntimeCharges.single_sum (binary := binary) (P := P) (cfg := publicCfg)
        (samplers tuple) (readersOf tuple) encode derive coin query c.cutoff c.threshold
        (listBound c binary P countBinary binaryCapacity cfg layout tuple)
        coinSampler (IdealRuntime.querySampler binary P countBinary binaryCapacity)
        rfl rfl (pc).toProfileParameters nonnegative (.finalSeal history body) H

private theorem frozenPair_mean [Nonempty (IdealRuntime.Answer binary P countBinary binaryCapacity)]
    (tuple : Tuple) (parent : Parent) (H : Point → Digest × Answer) (fallback : Answer) :
    (∑ response, ∑ first : Digest × Answer, ∑ second : Digest × Answer,
      twoFrozen tuple parent response H
        (first.1,StrandSampling.normalize (factor .batching trivial) fallback first.2)
        (second.1,StrandSampling.normalize (factor .opening trivial) fallback second.2)) ≤
      (Fintype.card (Digest × Answer) : ℚ)^2*pairBudget c binary P countBinary binaryCapacity cfg := by
  have bound : (pc).listBound ≤ Nat.card (First).Carrier := by
    change c.activeList ≤ Nat.card (First).Carrier
    rw [binaryCard c binary P countBinary binaryCapacity cfg]
    exact c.active_list_le_field
  exact StrandBackendCharges.runtime_pair_sum binary P countBinary binaryCapacity
    cfg derive c.threshold (source tuple) (pc) le_rfl c.active_bound bound parent H fallback

@[ext] structure CausalState (point : Point) where
  committed : Tuple
  prior : Fin point.rank → Answer

/-- The local test reads only an explicit tuple and the named ancestor
tape. A small tape representative adapts the existing readers; it neither
replays the adversary nor completes the adversary's query-prefix cache. -/
def stateCharge (fallback : Digest × Answer) (point : Point)
    (state : CausalState c binary P countBinary binaryCapacity point)
    (answer : Digest × Answer) : ℚ :=
  oneFrozen state.committed point (Protocol.PrefixState.tapeOracle fallback point state.prior)
    (answer.1,normalize c binary P countBinary binaryCapacity roleFits
      fallback.2 answer.2 point)

local notation "stateSingle" => stateCharge c binary P countBinary binaryCapacity
  cfg roleFits layout degreeFits hashPublic
  binaryShape binaryCapacityFits

theorem stateCharge_nonneg (fallback : Digest × Answer) (point : Point)
    (state : CausalState c binary P countBinary binaryCapacity point)
    (answer : Digest × Answer) : 0 ≤ stateSingle fallback point state answer := by
  unfold stateCharge frozenSingle
  exact Soundness.RuntimeCharges.single_nonneg ..

include binaryGeometry in
theorem stateCharge_mean (fallback : Digest × Answer) (point : Point)
    (state : CausalState c binary P countBinary binaryCapacity point) :
    (∑ answer, stateSingle fallback point state answer) ≤
      Fintype.card (Digest × Answer) *
        singleBudget c binary P countBinary binaryCapacity cfg point := by
  exact frozenSingle_mean c binary P countBinary binaryCapacity cfg roleFits
    layout degreeFits hashPublic
    binaryShape binaryGeometry binaryCapacityFits
    state.committed point fallback.2 (Protocol.PrefixState.tapeOracle fallback point state.prior)

/-- This is the actual runtime local charge, with the same tuple and
same challenge normalization, for every total oracle and every query. -/
theorem stateCharge_eq_runtime (fallback : Digest × Answer) (tuple : Tuple)
    (point : Point) (H : Point → Digest × Answer) (answer : Digest × Answer) :
    stateSingle fallback point ⟨tuple,point.priorAnswers H⟩ answer =
      oneFrozen tuple point H
        (answer.1,normalize c binary P countBinary binaryCapacity roleFits
          fallback.2 answer.2 point) := by
  unfold stateCharge
  exact frozenSingle_prior c binary P countBinary binaryCapacity cfg layout
    degreeFits hashPublic binaryShape binaryCapacityFits
    tuple point _ H (Protocol.PrefixState.tapeOracle_prior fallback point _) _

variable {valid : RuntimeVerifier.Point (g := g) (F' := F') (Base := Base) (Key := Key) → Prop}
variable (names : ByteOracleTransport.Codec
  (RuntimeVerifier.Point (g := g) (F' := F') (Base := Base) (Key := Key))
  (StrandSearch.Name Raw T) valid)
variable (context : T → Key)
variable (merkle : Codec Salt (Joint.Single.family
  (P.indexed countBinary).participant).Leaf Digest Enc)
variable (dec : RoleDecoders merkle) (root : Key → Digest) (bytes : Raw → Enc)
variable [Inhabited (Joint.Single.family (P.indexed countBinary).participant).Leaf]
variable {fuel : ℕ}
variable (tree : Tree
  ((RuntimeVerifier.Point (g := g) (F' := F') (Base := Base) (Key := Key)) ⊕
    StrandSearch.Name Raw T)
  (Digest × IdealRuntime.Answer binary P countBinary binaryCapacity) Out fuel)

local notation "tupleAt" => cutOracle names Input.context context First merkle dec root bytes tree
local notation "typed" => logicalOracle c binary P countBinary binaryCapacity roleFits
local notation "normal" => normalize c binary P countBinary binaryCapacity roleFits

/-- Auxiliary queries stay visible to the cut and transcript simulation,
but only a logical protocol boundary has an algebraic one-answer charge. -/
def single (fallback : Answer) (point : Tagged) (H : Tagged → Digest × Answer) (answer : Digest × Answer) : ℚ :=
  match point with
  | .inl p => oneFrozen (tupleAt H p.context) p (typed fallback H) (answer.1,normal fallback answer.2 p)
  | .inr _ => 0

def pair (fallback : Answer) (parent : Parent) (response : Response)
    (H : Tagged → Digest × Answer) (first second : Digest × Answer) : ℚ :=
  twoFrozen (tupleAt H (parent.point : Point).context) parent response (typed fallback H)
    (first.1,StrandSampling.normalize (factor .batching trivial) fallback first.2)
    (second.1,StrandSampling.normalize (factor .opening trivial) fallback second.2)

local notation "singleOf" => single c binary P countBinary binaryCapacity cfg roleFits layout
  degreeFits hashPublic binaryShape binaryCapacityFits
  names context merkle dec root bytes tree
local notation "pairOf" => pair c binary P countBinary binaryCapacity cfg roleFits layout
  hashPublic names context merkle dec root bytes tree

theorem single_nonneg (fallback : Answer) (point : Tagged) (H : Tagged → Digest × Answer) (answer : Digest × Answer) :
    0 ≤ singleOf fallback point H answer := by
  cases point with
  | inr _ => exact le_rfl
  | inl point => exact Soundness.RuntimeCharges.single_nonneg ..

theorem pair_nonneg (fallback : Answer) (parent : Parent) (response : Response)
    (H : Tagged → Digest × Answer) (first second : Digest × Answer) :
    0 ≤ pairOf fallback parent response H first second :=
  Soundness.RuntimeCharges.pair_nonneg ..

/-- The cut itself is fixed by stopping before this context's first query.
The old local off-answer lemma then applies to the frozen extracted tuple. -/
theorem single_off (fallback : Answer) (point : Tagged) (H H' : Tagged → Digest × Answer)
    (same : AgreeOff point H H') (answer : Digest × Answer) :
    singleOf fallback point H answer = singleOf fallback point H' answer := by
  cases point with
  | inr _ => rfl
  | inl point =>
      have cut := cutOracle_off names Input.context context First merkle dec root bytes tree H H' point same
      unfold single
      dsimp only
      rw [cut]
      exact Soundness.RuntimeCharges.single_off (samplers (tupleAt H' point.context)) (readersOf (tupleAt H' point.context))
        encode derive coin query c.cutoff c.threshold
        (RuntimeVerifier.encodeResponses_injective binary P publicCfg)
        point (typed fallback H) (typed fallback H')
        (logicalOracle_off c binary P countBinary binaryCapacity roleFits
          fallback H H' point same) _

theorem pair_off (fallback : Answer) (parent : Parent) (response : Response)
    (H H' : Tagged → Digest × Answer)
    (same : ∀ point, point ≠ .inl parent.point →
      point ≠ .inl (parent.child g.batchingIndex_next encode response) → H point = H' point)
    (first second : Digest × Answer) :
    pairOf fallback parent response H first second = pairOf fallback parent response H' first second := by
  let middle := Function.update H (.inl parent.point) (H' (.inl parent.point))
  have left : AgreeOff (.inl parent.point) H middle := by
    intro point different
    simp [middle,different]
  have right : AgreeOff (.inl (parent.child g.batchingIndex_next encode response)) middle H' := by
    intro point different
    by_cases atParent : point = .inl parent.point
    · simp [middle,atParent]
    · simpa [middle,atParent] using same point atParent different
  have cut : tupleAt H (parent.point : Point).context = tupleAt H' (parent.point : Point).context :=
    (cutOracle_off names Input.context context First merkle dec root bytes tree H middle parent.point left).trans
      (cutOracle_off names Input.context context First merkle dec root bytes tree middle H'
        (parent.child g.batchingIndex_next encode response) right)
  unfold pair
  rw [cut]
  apply Soundness.RuntimeCharges.pair_off (binary := binary) (P := P) (cfg := publicCfg)
    (S := source (tupleAt H' (parent.point : Point).context))
    encode derive coin query c.threshold parent response (typed fallback H) (typed fallback H')
  · intro point notParent notChild
    have agree := same (.inl point) (fun equal => notParent (Sum.inl.inj equal))
      (fun equal => notChild (Sum.inl.inj equal))
    simp only [logicalOracle,agree]

/-- Non-protocol raw inputs have zero algebraic allowance. They remain
available for the separate speculative-query and Merkle accounting. -/
def taggedBudget (point : Tagged) : ℚ :=
  Sum.elim
    (singleBudget c binary P countBinary binaryCapacity cfg)
    (fun _ => 0) point

include binaryGeometry in
theorem single_mean (fallback : Answer) (point : Tagged) (H : Tagged → Digest × Answer) :
    (∑ answer, singleOf fallback point H answer) ≤
      Fintype.card (Digest × Answer)*
        taggedBudget c binary P countBinary binaryCapacity cfg point := by
  cases point with
  | inr name => simp only [single,taggedBudget,Sum.elim_inr,sum_const_zero,mul_zero,le_refl]
  | inl point =>
      exact frozenSingle_mean c binary P countBinary binaryCapacity
        cfg roleFits layout degreeFits hashPublic
        binaryShape binaryGeometry binaryCapacityFits
        (tupleAt H point.context) point fallback (typed fallback H)

theorem pair_mean (fallback : Answer) (parent : Parent) (H : Tagged → Digest × Answer) :
    (∑ response, ∑ first, ∑ second, pairOf fallback parent response H first second) ≤
      (Fintype.card (Digest × Answer) : ℚ)^2*
        pairBudget c binary P countBinary binaryCapacity cfg := by
  letI : Nonempty Answer := ⟨fallback⟩
  exact frozenPair_mean c binary P countBinary binaryCapacity
    cfg layout hashPublic (tupleAt H (parent.point : Point).context)
    parent (typed fallback H) fallback

include binaryGeometry in
/-- The runtime's actual frontend and joint backend charges, sharing one
query domain and one cut-selected witness pair. All counting and independence
laws follow from the decoded protocol and the stopped execution above. -/
def localProof (fallback : Answer) :
    Composition.LocalCharges Tagged Digest Answer Parent Response where
  parent parent := .inl parent.point
  child parent response := .inl (parent.child g.batchingIndex_next encode response)
  distinct parent response equal := parent.point_ne_child g.batchingIndex_next encode response (Sum.inl.inj equal)
  single := singleOf fallback
  pair := pairOf fallback
  single_nonneg := single_nonneg c binary P countBinary binaryCapacity
    cfg roleFits layout degreeFits hashPublic binaryShape binaryCapacityFits names context merkle dec root bytes tree fallback
  pair_nonneg := pair_nonneg c binary P countBinary binaryCapacity
    cfg roleFits layout hashPublic names context merkle dec root bytes tree fallback
  single_off := single_off c binary P countBinary binaryCapacity
    cfg roleFits layout degreeFits hashPublic binaryShape binaryCapacityFits names context merkle dec root bytes tree fallback
  pair_off := pair_off c binary P countBinary binaryCapacity
    cfg roleFits layout hashPublic names context merkle dec root bytes tree fallback
  singleBudget := taggedBudget c binary P countBinary binaryCapacity cfg
  pairBudget _ := pairBudget c binary P countBinary binaryCapacity cfg
  single_mean := single_mean c binary P countBinary binaryCapacity
    cfg roleFits layout degreeFits hashPublic
    binaryShape binaryGeometry binaryCapacityFits
    names context merkle dec root bytes tree fallback
  pair_mean := pair_mean c binary P countBinary binaryCapacity
    cfg roleFits layout hashPublic names context merkle dec root bytes tree fallback

local notation "proofOf" => localProof c binary P countBinary binaryCapacity
  cfg roleFits layout degreeFits hashPublic
  binaryShape binaryGeometry binaryCapacityFits
  names context merkle dec root bytes tree

section Cover
local instance runtimeLeafInhabited : Inhabited (RuntimeVerifier.Family binary P publicCfg).Leaf := by
  change Inhabited (Joint.Single.family First).Leaf
  infer_instance

variable {Request : Type}
variable (earlier : Request → Replay.Encoding g F' (RuntimeVerifier.Authentication (g := g)) Key
  (RuntimeVerifier.Block (g := g) (F' := F') (Base := Base))
  (IdealRuntime.Answer binary P countBinary binaryCapacity))
local notation "Output" => RuntimeAdaptiveVerifier.Output (g := g) (F' := F') (Request := Request)
local notation "Decoded" => RuntimeVerifier.Decoded binary P publicCfg
local notation "encodings" => RuntimeAdaptiveVerifier.encodings binary P publicCfg earlier
local notation "M" => RuntimeAdaptiveVerifier.chain binary P publicCfg earlier

/-- Both decoded field statements are authenticated against the same tuple
from the output's commitment-context cut. Witness selection is consequently
shared by every later frontend and backend check. -/
def authentication (output : Output) (H : Tagged → Digest × Answer) (decoded : Decoded) :=
  ZkJoint.authenticate decoded.statement
    (tupleAt H ((encodings output.request).context output.proof)) decoded.coin
    (RuntimeVerifier.responses binary P publicCfg output.proof) c.cutoff

local notation "auth" => authentication c binary P countBinary binaryCapacity
  cfg names context merkle dec root bytes tree earlier

variable (layoutCorrect : StatementCompiler.addresses P binary.cells = some layout)

include binaryGeometry layoutCorrect in
/-- Successful decoding and the explained joint opening force one of the
actual local charges whenever the pair recovered by transcript-assisted
decoding does not satisfy the decoded application. Query order and the final seal are separate strand
properties; no execution or algebraic-cover certificate is assumed here. -/
theorem decoded_cover (fallback : Answer) (output : Output) (H : Tagged → Digest × Answer)
    (decoded : Decoded)
    (decodedCorrect : RuntimeAdaptiveVerifier.decode binary P publicCfg earlier hashPublic draw
      output (typed fallback H) = some decoded)
    (verified : let a := auth output H decoded
      JointResponse.Verify First a.statement a.oracle a.coin a.response decoded.query)
    (failed : ¬ ∃ witness, (auth output H decoded).recover = some witness ∧
      decoded.application.True witness) :
    (proofOf fallback).Covers (rounds := g.roles.length)
      (fun index => .inl ((M).point output (typed fallback H) index)) H := by
  let logical := typed fallback H
  let tuple := tupleAt H ((encodings output.request).context output.proof)
  have covered := Soundness.RuntimeCharges.decoded_charge_cover binary P publicCfg earlier
    hashPublic layout c.cutoff (fun _ _ => tuple) (fun _ _ _ _ => rfl)
    (samplers tuple) binaryShape binaryCapacityFits draw
    layoutCorrect binaryGeometry c.threshold output logical decoded decodedCorrect verified failed
  have common index : ((M).point output logical index).context = (encodings output.request).context output.proof := by
    rw [RuntimeAdaptiveVerifier.point_eq]
    exact (encodings output.request).point_context (publicCfg).initialLink output.proof logical index
  rcases covered with ⟨index,bounded,charged⟩ | ⟨index,bounded,parent,response,parentPoint,childPoint,charged⟩
  · refine Or.inl ⟨index,bounded,?_⟩
    change 1 ≤ singleOf fallback (.inl ((M).point output logical index)) H
      (H (.inl ((M).point output logical index)))
    unfold single
    dsimp only
    rw [common index]
    exact charged
  · refine Or.inr ⟨index,bounded,parent,response,congrArg Sum.inl parentPoint,congrArg Sum.inl childPoint,?_⟩
    change 1 ≤ pairOf fallback parent response H (H (.inl parent.point))
      (H (.inl (parent.child g.batchingIndex_next encode response)))
    have parentContext : (parent.point : Point).context = (encodings output.request).context output.proof :=
      (congrArg Input.context parentPoint).trans (common index)
    have batching : (parent.point : Point).role = some .batching := by
      simp only [BackendQueries.Parent.point,Input.role,g.get_batchingIndex]
    have opening : (parent.child g.batchingIndex_next encode response : Point).role = some .opening := by
      change some (g.roles.get ⟨g.batchingIndex.val+1,g.batchingIndex_next⟩) = some .opening
      rw [show (⟨g.batchingIndex.val+1,g.batchingIndex_next⟩ : Fin g.roles.length) = g.openingIndex from
        Fin.ext g.openingIndex_val.symm]
      exact congrArg some g.get_openingIndex
    have first := normalize_role c binary P countBinary binaryCapacity roleFits
      fallback (H (.inl parent.point)).2 parent.point .batching batching trivial
    have second := normalize_role c binary P countBinary binaryCapacity roleFits
      fallback (H (.inl (parent.child g.batchingIndex_next encode response))).2
      (parent.child g.batchingIndex_next encode response) .opening opening trivial
    unfold pair
    rw [parentContext]
    change 1 ≤ twoFrozen tuple parent response logical _ _
    change 1 ≤ twoFrozen tuple parent response logical _ _ at charged
    dsimp only [logical,logicalOracle] at charged
    rw [first,second] at charged
    exact charged

end Cover

local notation "cutFrom" => prefixOracle names Input.context context First merkle dec root bytes
local notation "norm" => normalize c binary P countBinary binaryCapacity roleFits

def stateFromPrefix (fallback : Digest × Answer) (point : Point)
    (past : List (Tagged × (Digest × Answer))) :
    CausalState c binary P countBinary binaryCapacity point :=
  ⟨cutFrom past point.context, fun i =>
    norm fallback.2 (Protocol.PrefixState.lookup fallback past (.inl (point.priorPoints i))).2
      (point.priorPoints i)⟩

local notation "fromPrefix" => stateFromPrefix c binary P countBinary binaryCapacity
  roleFits names context merkle dec root bytes

/-- The direct state contains the same original-cut paired tuple and every
strict ancestor challenge used by the runtime. This proof does not construct
a completed prefix oracle or replay the adversary on such a completion. -/
theorem stateFromPrefix_eq {fuel : ℕ}
    (tree : Tree Tagged (Digest × Answer) Out fuel) (H : Tagged → Digest × Answer)
    (fallback : Digest × Answer) (point : Point)
    (past rest : List (Tagged × (Digest × Answer))) (a : Digest × Answer)
    (executed : (tree.run H).2 = past ++ (.inl point,a)::rest)
    (ancestors : ∀ i : Fin point.rank, (.inl (point.priorPoints i) : Tagged) ∈ past.map Prod.fst) :
    fromPrefix fallback point past =
      ⟨cutOracle names Input.context context First merkle dec root bytes tree H point.context,
        point.priorAnswers
          (logicalOracle c binary P countBinary binaryCapacity
            roleFits fallback.2 H)⟩ := by
  apply CausalState.ext
  · exact prefixOracle_eq_original names Input.context context First merkle dec root bytes
      tree H past rest point a executed
  · funext i
    have known := Protocol.PrefixState.lookup_agrees fallback past H (fun qa member => by
      apply Tree.trace_sound tree H qa
      rw [executed]
      exact List.mem_append_left _ member) (.inl (point.priorPoints i)) (ancestors i)
    change norm fallback.2 (Protocol.PrefixState.lookup fallback past (.inl (point.priorPoints i))).2
      (point.priorPoints i) = norm fallback.2 (H (.inl (point.priorPoints i))).2 (point.priorPoints i)
    rw [known]

theorem prefixCharge_eq_runtime {fuel : ℕ}
    (tree : Tree Tagged (Digest × Answer) Out fuel) (H : Tagged → Digest × Answer)
    (fallback : Digest × Answer) (point : Point)
    (past rest : List (Tagged × (Digest × Answer))) (a : Digest × Answer)
    (executed : (tree.run H).2 = past ++ (.inl point,a)::rest)
    (ancestors : ∀ i : Fin point.rank, (.inl (point.priorPoints i) : Tagged) ∈ past.map Prod.fst) :
    stateSingle fallback point (fromPrefix fallback point past) a =
      Soundness.LocalCharges.single c binary P countBinary binaryCapacity cfg roleFits
        layout degreeFits hashPublic binaryShape binaryCapacityFits
        names context merkle dec root bytes tree fallback.2 (.inl point) H a := by
  rw [stateFromPrefix_eq c binary P countBinary binaryCapacity roleFits
    names context merkle dec root bytes tree H fallback point past rest a executed ancestors]
  exact stateCharge_eq_runtime c binary P countBinary binaryCapacity cfg roleFits
    layout degreeFits hashPublic binaryShape binaryCapacityFits
    fallback _ point _ a

def CausalStateFor : Tagged → Type
  | .inl point => CausalState c binary P countBinary binaryCapacity point
  | .inr _ => Unit

include binaryGeometry in
def causalCharges (fallback : Digest × Answer) :
    Survival.CausalCharges Tagged (Digest × Answer)
      (CausalStateFor c binary P countBinary binaryCapacity) where
  extract point past := match point with
    | .inl p => fromPrefix fallback p past
    | .inr _ => ()
  single point state a := match point with
    | .inl p => stateSingle fallback p state a
    | .inr _ => 0
  budget := taggedBudget c binary P countBinary binaryCapacity cfg
  nonneg point state a := by
    cases point with
    | inl p =>
        exact stateCharge_nonneg c binary P countBinary binaryCapacity
          cfg roleFits layout degreeFits hashPublic
          binaryShape binaryCapacityFits fallback p state a
    | inr _ => exact le_rfl
  mean point state := by
    cases point with
    | inl p =>
        exact stateCharge_mean c binary P countBinary binaryCapacity
          cfg roleFits layout degreeFits hashPublic
          binaryShape binaryGeometry binaryCapacityFits fallback p state
    | inr _ => simp only [sum_const_zero, taggedBudget, Sum.elim_inr, mul_zero, le_refl]

variable [Fintype Key] [Fintype Base] [Fintype F']

/-- The adjacent backend pair is charged at its parent together with the
rank test. The resulting bound takes one maximum across roles; it does not
allocate a fresh adversarial query budget to every subprotocol or field. -/
theorem localProof_budget_le (fallback : Answer) (point : Tagged) :
    (proofOf fallback).budget point ≤
      Sum.elim (fun _ => 2/((Adapter.Mdoc.binaryOrder-1:ℕ):ℚ)) (fun _ => 0) point := by
  cases point with
  | inr name =>
      simp only [Composition.LocalCharges.budget,localProof,taggedBudget,Sum.elim_inr,
        reduceCtorEq,↓reduceIte,sum_const_zero,add_zero,le_refl]
  | inl point =>
      simp only [Composition.LocalCharges.budget,localProof,taggedBudget,Sum.elim_inl,Sum.inl.injEq]
      have parentBound : (pc).rankError+pairBudget c binary P
          countBinary binaryCapacity cfg ≤
          2/((Adapter.Mdoc.binaryOrder-1:ℕ):ℚ) :=
        c.parameters_parent_budget_le First
          (binaryCard c binary P countBinary binaryCapacity cfg)
      have openingBound : RoleBudgets.openingBudget (s := c.s) (n := c.n) (t := c.t)
          c.cutoff c.threshold ≤ 2/((Adapter.Mdoc.binaryOrder-1:ℕ):ℚ) := by
        change Standalone.ParameterBounds.openingBudget c.n c.s c.t c.activeCutoff c.binaryCutoff ≤ _
        exact c.opening_budget_le
      exact Soundness.RuntimeCharges.point_budget_le (binary := binary) (P := P)
        (cfg := publicCfg) (L := c.binaryList)
        encode c.cutoff c.threshold (RuntimeVerifier.encodeResponses_injective binary P publicCfg)
        (pc).toProfileParameters
        (pairBudget c binary P countBinary binaryCapacity cfg)
        (2/((Adapter.Mdoc.binaryOrder-1:ℕ):ℚ))
        (c.round_budget_le cfg.card) parentBound openingBound
        (by norm_num [Adapter.Mdoc.binaryOrder]) point

/-- The batching position retains the exact rank and high-response
coefficient, before the old profile theorem rounds it up to the role maximum. -/
theorem batching_budget_eq [budgetDecidable : DecidableEq Tagged] (fallback : Answer) (parent : Parent) :
    (proofOf fallback).budget (.inl parent.point) =
      Standalone.ParameterBounds.parentBudget c.n c.k c.s c.t c.activeCutoff c.activeList := by
  simp only [Composition.LocalCharges.budget, localProof, taggedBudget, Sum.elim_inl, Sum.inl.injEq]
  rw [BackendOracle.parent_mass, BackendOracle.parentOf_point]
  have appZero : RuntimeAdaptiveCharges.budget (B := B) c.binaryList (parent.point : Point) = 0 := by
    simp only [RuntimeAdaptiveCharges.budget, BackendQueries.Parent.point, Input.role,
      g.get_batchingIndex, Standalone.ApplicationCharging.roundBudget]
  unfold singleBudget Soundness.RuntimeCharges.budget
  rw [appZero]
  simp only [BackendOracle.singleBudget, BackendOracle.parentOf_point, zero_add]
  exact Standalone.CertifiedProfile.parameters_parent_eq c First
    (binaryCard c binary P countBinary binaryCapacity cfg)

/-- Only batching inputs have backend cost in the stopped family. Auxiliary
hash names are left with their entire opaque allowance available. -/
theorem stopped_budget_le [budgetDecidable : DecidableEq Tagged] (fallback : Answer) (allowance : ℚ)
    (parentBound : Standalone.ParameterBounds.parentBudget c.n c.k c.s c.t c.activeCutoff c.activeList ≤ allowance)
    (point : Tagged) :
    (Survival.StoppedCharges.restrict (proofOf fallback)
      (LfzkV2.Current.Soundness.RuntimeRoles.marked g.batchingIndex)).budget point ≤
        if LfzkV2.Current.Soundness.RuntimeRoles.marked g.batchingIndex point && !LfzkV2.Current.Soundness.RuntimeRoles.auxiliary point
          then allowance else 0 := by
  rw [Survival.StoppedCharges.restrict_budget _ _
    (fun parent => LfzkV2.Current.Soundness.RuntimeRoles.marked_parent g.batchingIndex parent)]
  cases point with
  | inr name =>
      simp only [LfzkV2.Current.Soundness.RuntimeRoles.marked, LfzkV2.Current.Soundness.RuntimeRoles.auxiliary, Bool.not_true,
        Bool.and_false, Bool.false_eq_true, if_false, if_true, Composition.LocalCharges.budget,
        localProof, taggedBudget, Sum.elim_inr, reduceCtorEq, sum_const_zero, add_zero, le_refl]
  | inl point =>
      cases hp : Current.BackendOracle.parentOf (i := g.batchingIndex) point with
      | none => simp only [LfzkV2.Current.Soundness.RuntimeRoles.marked, hp, Option.isSome_none, Bool.false_eq_true,
          if_false, Bool.false_and, le_refl]
      | some parent =>
          have same := Current.BackendOracle.parentOf_spec hp
          subst point
          simp only [LfzkV2.Current.Soundness.RuntimeRoles.marked, LfzkV2.Current.Soundness.RuntimeRoles.auxiliary,
            Current.BackendOracle.parentOf_point, Option.isSome_some, if_true, Bool.not_false, Bool.and_true]
          rw [batching_budget_eq]
          exact parentBound


end Runtime
end LfzkV2.Standalone.Soundness.LocalCharges
