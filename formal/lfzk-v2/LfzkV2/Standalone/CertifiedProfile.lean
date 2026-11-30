import LfzkV2.Current.CertifiedProfile
import LfzkV2.Standalone.JointMass
import LfzkV2.Standalone.ApplicationCharging

/-! A checked numerical profile of the standalone (one GF(2^128) participant)
proof (`Current.CertifiedProfile` for one field). The certificate carries the
coding bounds of the one participant and its budgets; the prime-field terms
of the two-field certificate are absent. -/
noncomputable section
namespace LfzkV2.Standalone
open LfzkV2.Current
open RecursivePolygero ProfileAnalysis Current.ParameterBounds Counting
open scoped Classical

namespace ParameterBounds

/-- One field's exceptional rank charge plus its share of the bounded
active-label family. -/
def parentBudget (n k s t a L : ℕ) : ℚ :=
  rankError n k s Adapter.Mdoc.binaryOrder +
    (1/(Adapter.Mdoc.binaryOrder:ℚ))*(1-tail n t (a-1)+(L:ℚ)*tail n t (a-1))

/-- The one participant's opening: the active-family tail and the
outside-list tail. -/
def openingBudget (n s t a b : ℕ) : ℚ :=
  tail n t (a-1)+tail n t (b+s-1)

end ParameterBounds

structure CertifiedProfile where
  rate : ℕ
  k : ℕ
  s : ℕ
  n : ℕ
  t : ℕ
  rate_eq : n = rate*k
  activeCutoff : ℕ
  activeList : ℕ
  binaryCutoff : ℕ
  binaryList : ℕ
  positive_degree : 1 ≤ k
  query_pos : 0 < t
  large_le_active : max (k+2*s+1) (2*k+s) ≤ activeCutoff
  active_le_columns : activeCutoff ≤ n
  active_list_le_field : activeList ≤ Adapter.Mdoc.binaryOrder
  active_bound : CodingTheory.UniformFamilyBound n activeCutoff (k+2*s-1) activeList
  binary_candidates : CodingTheory.UniformFamilyBound n binaryCutoff (k-1) binaryList
  binary_overlap_lt : k-1 < binaryCutoff
  threshold_condition : DiscreteThreshold.Condition activeList
    (tail n t (k+2*s-1)) (tail n t (activeCutoff-1))
  threshold_lt_one : tail n t (activeCutoff-1) < 1
  binary_rank_small : rankError n k s Adapter.Mdoc.binaryOrder +
    1/(Adapter.Mdoc.binaryOrder:ℚ) < 1
  parent_budget_le : ParameterBounds.parentBudget n k s t activeCutoff activeList ≤
    2/((Adapter.Mdoc.binaryOrder-1:ℕ):ℚ)
  opening_budget_le : ParameterBounds.openingBudget n s t activeCutoff binaryCutoff ≤
    2/((Adapter.Mdoc.binaryOrder-1:ℕ):ℚ)
  fingerprint_budget_le : (binaryList.choose 2:ℚ)/(Adapter.Mdoc.binaryOrder:ℚ)^2 ≤
    2/((Adapter.Mdoc.binaryOrder-1:ℕ):ℚ)

namespace CertifiedProfile
variable (c : CertifiedProfile)

def threshold : ℚ := tail c.n c.t (c.activeCutoff-1)
def cutoff : ℕ := c.binaryCutoff

/-- The two-field certificate's binary half: the same profile, coding
bounds and per-field rank check. Its budgets dominate the one-field ones. -/
def ofJoint (c : Current.CertifiedProfile) : CertifiedProfile where
  rate := c.rate
  k := c.k
  s := c.s
  n := c.n
  t := c.t
  rate_eq := c.rate_eq
  activeCutoff := c.activeCutoff
  activeList := c.activeList
  binaryCutoff := c.binaryCutoff
  binaryList := c.binaryList
  positive_degree := c.positive_degree
  query_pos := c.query_pos
  large_le_active := c.large_le_active
  active_le_columns := c.active_le_columns
  active_list_le_field := c.active_list_le_field
  active_bound := c.active_bound
  binary_candidates := c.binary_candidates
  binary_overlap_lt := c.binary_overlap_lt
  threshold_condition := c.threshold_condition
  threshold_lt_one := c.threshold_lt_one
  binary_rank_small := c.binary_rank_small
  parent_budget_le := by
    refine le_trans ?_ c.parent_budget_le
    have hθ : 0 ≤ tail c.n c.t (c.activeCutoff-1) := by unfold tail; positivity
    have hm : 0 ≤ 1-tail c.n c.t (c.activeCutoff-1)+(c.activeList:ℚ)*tail c.n c.t (c.activeCutoff-1) :=
      add_nonneg (sub_nonneg.mpr c.threshold_lt_one.le) (mul_nonneg (Nat.cast_nonneg _) hθ)
    have hr : 0 ≤ rankError c.n c.k c.s Adapter.Mdoc.primeOrder := by unfold rankError; positivity
    have hp : (0:ℚ) ≤ 1/(Adapter.Mdoc.primeOrder:ℚ) := by positivity
    unfold ParameterBounds.parentBudget Current.ParameterBounds.parentBudget
    nlinarith [mul_nonneg hp hm]
  opening_budget_le := by
    refine le_trans ?_ c.opening_budget_le
    have h : 0 ≤ tail c.n c.t (c.primeCutoff+c.s-1) := by unfold tail; positivity
    unfold ParameterBounds.openingBudget Current.ParameterBounds.openingBudget
    linarith
  fingerprint_budget_le := by
    refine le_trans ?_ c.fingerprint_budget_le
    have h : (0:ℚ) ≤ (c.primeList.choose 2:ℚ)/(Adapter.Mdoc.primeOrder:ℚ)^2 := by positivity
    linarith

section Parameters
variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

/-- The concrete field's checked column geometry. -/
def parameters (I : Instance F) (hn : I.n = c.n) (hk : I.r+I.w = c.k)
    (hs : I.s = c.s) (ht : I.t = c.t) (hq : Nat.card F = Adapter.Mdoc.binaryOrder) :
    HahnSystemCertificate I := by
  have hlarge := c.large_le_active
  have hcolumns := c.active_le_columns
  let base : ProfileParameters I := {
    positive_degree := by simpa only [hk] using c.positive_degree
    large_le := by simp only [hn, hk, hs]; omega
    query_pos := by have := c.query_pos; omega
    overlap_lt := by simp only [hn, hk, hs]; omega }
  refine {
    toProfileParameters := base
    columnCutoff := c.activeCutoff
    listBound := c.activeList
    threshold := c.threshold
    large_le_cutoff := ?_
    cutoff_le_n := by simpa only [hn] using c.active_le_columns
    active_bound := ?_
    floor_le := ?_
    threshold_lt_one := c.threshold_lt_one
    excess_condition := ?_
    field_error_lt_one := ?_ }
  · simpa only [ProfileParameters.largeSize, ProfileParameters.coreSize, hk, hs, two_mul, Nat.add_assoc] using hlarge
  · apply Or.inl
    simpa only [hn, ProfileParameters.overlapSize, hk, hs, two_mul, Nat.add_assoc] using c.active_bound
  · change (((c.activeCutoff-1).choose I.t:ℚ)/I.n.choose I.t) ≤ c.threshold
    rw [hn, ht]
    exact le_rfl
  · apply Or.inr
    apply Or.inr
    have hcount : c.activeList ≤ Nat.card F := by
      rw [hq]; exact c.active_list_le_field
    rw [min_eq_right hcount]
    simpa only [ProfileParameters.overlapSize, hn, hk, hs, ht, threshold, tail, two_mul, Nat.add_assoc]
      using c.threshold_condition
  · change (I.n.choose (I.r+I.w+I.s+I.s+1):ℚ)/(Nat.card F:ℚ)^(I.s+1)+
      1/(Nat.card F:ℚ) < 1
    rw [hn, hk, hs, hq]
    simpa only [rankError, two_mul, Nat.add_assoc] using c.binary_rank_small

omit [Fintype F] [DecidableEq F] in
theorem parameters_rankError (I : Instance F) (hn : I.n = c.n) (hk : I.r+I.w = c.k)
    (hs : I.s = c.s) (ht : I.t = c.t) (hq : Nat.card F = Adapter.Mdoc.binaryOrder) :
    (c.parameters I hn hk hs ht hq).rankError = rankError c.n c.k c.s (Nat.card F) := by
  change (I.n.choose (I.r+I.w+I.s+I.s+1):ℚ)/(Nat.card F:ℚ)^(I.s+1) = _
  rw [hn, hk, hs]
  simp only [rankError, two_mul, Nat.add_assoc]
end Parameters

theorem parameters_parent_eq (P : Joint.Participant c.k c.s c.n c.t)
    (hP : Nat.card P.Carrier = Adapter.Mdoc.binaryOrder) :
    let pc := c.parameters P.backend P.columns P.dimension P.batching P.openings hP
    pc.rankError+JointResponse.activeHighBudget P pc =
      ParameterBounds.parentBudget c.n c.k c.s c.t c.activeCutoff c.activeList := by
  intro pc
  rw [c.parameters_rankError P.backend P.columns P.dimension P.batching P.openings hP, hP]
  simp only [JointResponse.activeHighBudget, pc, CertifiedProfile.parameters, CertifiedProfile.threshold,
    hP, ParameterBounds.parentBudget]

/-- The actual rank term and the bounded response family fit one
parent-query budget. -/
theorem parameters_parent_budget_le (P : Joint.Participant c.k c.s c.n c.t)
    (hP : Nat.card P.Carrier = Adapter.Mdoc.binaryOrder) :
    let pc := c.parameters P.backend P.columns P.dimension P.batching P.openings hP
    pc.rankError+JointResponse.activeHighBudget P pc ≤
      2/((Adapter.Mdoc.binaryOrder-1:ℕ):ℚ) := by
  intro pc
  rw [c.parameters_parent_eq P hP]
  exact c.parent_budget_le

/-- The fingerprint cap and the frontend rounds fit the same role maximum. -/
theorem round_budget_le {B : Type} [Fintype B]
    (hB : Fintype.card B = Adapter.Mdoc.binaryOrder) (role : Role) :
    ApplicationCharging.roundBudget B c.binaryList role ≤
      2/((Adapter.Mdoc.binaryOrder-1:ℕ):ℚ) := by
  cases role with
  | fingerprint => simpa only [ApplicationCharging.roundBudget, hB] using c.fingerprint_budget_le
  | inputAssertions side entries =>
      cases side <;> norm_num [ApplicationCharging.roundBudget, hB, Adapter.Mdoc.binaryOrder]
  | assertions side stage entries fragments =>
      cases side <;> norm_num [ApplicationCharging.roundBudget, hB, Adapter.Mdoc.binaryOrder]
  | sumcheck side stage index =>
      cases side <;> norm_num [ApplicationCharging.roundBudget, hB, Adapter.Mdoc.binaryOrder]
  | terminal side stage =>
      cases side <;> norm_num [ApplicationCharging.roundBudget, hB, Adapter.Mdoc.binaryOrder]
  | combine side stage entries fragments last =>
      cases side <;> norm_num [ApplicationCharging.roundBudget, hB, Adapter.Mdoc.binaryOrder]
  | rowBatching | batching | opening | conversion =>
      simp only [ApplicationCharging.roundBudget]
      positivity
  | packing =>
      norm_num [ApplicationCharging.roundBudget, hB, Adapter.Mdoc.binaryOrder]

/-- Projecting complete committed tableaux cannot enlarge the selected
witness list, even when several backend lifts have the same selected cells. -/
theorem binary_projected_card {Index : Type} [Fintype Index]
    (P : Joint.Participant c.k c.s c.n c.t) (W : P.Oracle)
    (view : (Counting.tupleCounts P.backend).Index → WitnessSelection.Candidate P.Carrier Index) :
    ((committedCandidates P.backend W c.binaryCutoff).image view).card ≤ c.binaryList := by
  apply Finset.card_image_le.trans
  apply committedCandidates_card_le
  · rw [P.dimension]; exact c.binary_overlap_lt
  · simpa only [P.columns, P.dimension] using c.binary_candidates

end CertifiedProfile
end LfzkV2.Standalone
