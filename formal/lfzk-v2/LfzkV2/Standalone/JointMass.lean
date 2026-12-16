import LfzkV2.Standalone.JointResponse
import polygero.FiatShamir.Nonrecursive

/-! Summed mass of complete responses whose extraction fails, for the
standalone participant (`Current.JointMass` for one field). The parent answer
samples the coin; the child answer samples the columns. The joint-family
counting runs against the trivial analysis partner of `JointResponse`. -/
noncomputable section
namespace LfzkV2.Standalone.JointResponse
open RecursivePolygero LigeroFamily Finset Local Local.Polygero ProfileAnalysis Counting
open scoped Classical

variable {k s n t : ℕ} (P : Joint.Participant k s n t)

private theorem partner_overlap {overlap : ℕ} :
    ∀ (r r' : Unit) (T T' : Finset (Fin n)), T ∈ partner r → T' ∈ partner r' → r ≠ r' →
      (T ∩ T').card ≤ overlap :=
  fun r r' _ _ _ _ h => (h (Subsingleton.elim r r')).elim

theorem capacity_excess (p : HahnSystemCertificate P.backend)
    (W : Oracle P) (T : Finset (Label P W)) (hT : T.card ≤ Nat.card P.Carrier) :
    ∑ d ∈ T, max 0 (capacity P W d-p.threshold) ≤ 1-p.threshold := by
  have hk : 1 ≤ k := by simpa only [P.dimension] using p.positive_degree
  apply JointFamilies.capacity_excess (P.associated W) partner
    (overlap := k+2*s-1) (q := Nat.card P.Carrier)
    (cutoff := p.columnCutoff) (bound := p.listBound)
    (by simpa only [P.columns, P.openings] using Nat.choose_pos P.backend.query_le)
    p.threshold_lt_one.le
    (by simpa only [ProfileParameters.overlapSize, P.dimension, P.batching] using p.overlap_lt_cutoff)
    (by simpa only [ProfileParameters.columnFloorAt, P.columns, P.openings] using p.floor_le)
    (P.associated_overlap hk W) partner_overlap
    (by simpa only [ProfileParameters.overlapSize, P.dimension, P.batching, P.columns] using p.active_bound)
    (by simpa only [ProfileParameters.overlapSize, P.dimension, P.batching, P.columns,
      P.openings] using p.excess_condition) T hT

private theorem capacity_gap (p : HahnSystemCertificate P.backend)
    (ε : ℚ) (hε : p.error ≤ ε) :
    1-p.threshold ≤ (Nat.card P.Carrier : ℚ)*(ε-p.threshold) := by
  have hq : (0 : ℚ) < Nat.card P.Carrier := by exact_mod_cast Nat.card_pos (α := P.Carrier)
  have hgap := (div_le_iff₀ hq).mp (NonrecursiveFS.error_gap P.backend p)
  nlinarith

theorem capacity_high_mass (p : HahnSystemCertificate P.backend)
    (W : Oracle P) (ε : ℚ) (hε : p.error ≤ ε) :
    (∑ d : Label P W, if ε < capacity P W d then capacity P W d else 0) ≤
      1-p.threshold+((Nat.card P.Carrier : ℚ)-1)*p.threshold := by
  rw [← sum_filter]
  exact RestrictedExcess.high_mass_of_restricted (capacity P W) (Nat.card P.Carrier) Nat.card_pos
    p.threshold ε p.threshold_nonneg ((NonrecursiveFS.threshold_le_error P.backend p).trans hε)
    (capacity_gap P p ε hε) (capacity_excess P p W)

/-- Every high-capacity label has an actual associated set reaching the
active cutoff, so a uniform family certificate bounds the complete label set. -/
theorem capacity_high_card_le_active (p : HahnSystemCertificate P.backend)
    (W : Oracle P) (ε : ℚ) (hθ : p.threshold ≤ ε)
    (hactive : CodingTheory.UniformFamilyBound n p.columnCutoff (k+2*s-1) p.listBound) :
    (univ.filter fun d : Label P W => ε < capacity P W d).card ≤ p.listBound := by
  let D := JointFamilies.capacitySet (P.associated W) partner
  have hk : 1 ≤ k := by simpa only [P.dimension] using p.positive_degree
  have hoverlap : k+2*s-1 < p.columnCutoff := by
    simpa only [ProfileParameters.overlapSize, P.dimension, P.batching] using p.overlap_lt_cutoff
  have hfloor : (((p.columnCutoff-1).choose t : ℚ)/n.choose t) ≤ p.threshold := by
    simpa only [ProfileParameters.columnFloorAt, P.columns, P.openings] using p.floor_le
  apply DirectBinomial.active_card_le_of_uniformFamilyBound _ D p.columnCutoff (k+2*s-1)
    p.listBound hoverlap ?_ ?_ hactive
  · intro d hd
    have hgt := hθ.trans_lt (mem_filter.mp hd).2
    have hsize := DirectBinomial.size_ge_of_choose_div_gt
      (show 0 < n.choose t by simpa only [P.columns, P.openings] using Nat.choose_pos P.backend.query_le)
      hfloor hgt
    simpa only [D, (JointFamilies.capacitySet_spec (P.associated W) partner d).2] using hsize
  · intro d _ e _ hne
    exact associated_overlap P hk W d e _ _
      (JointFamilies.capacitySet_spec (P.associated W) partner d).1
      (JointFamilies.capacitySet_spec (P.associated W) partner e).1 hne

/-- Restricted excess applies to the whole active family because its size is
at most the certified list bound, and that bound is at most q. -/
theorem capacity_high_mass_active (p : HahnSystemCertificate P.backend)
    (W : Oracle P) (ε : ℚ) (hθ : p.threshold ≤ ε)
    (hactive : CodingTheory.UniformFamilyBound n p.columnCutoff (k+2*s-1) p.listBound)
    (hbound : p.listBound ≤ Nat.card P.Carrier) :
    (∑ d : Label P W, if ε < capacity P W d then capacity P W d else 0) ≤
      1-p.threshold+(p.listBound : ℚ)*p.threshold := by
  let T := univ.filter fun d : Label P W => ε < capacity P W d
  have hc : T.card ≤ p.listBound := capacity_high_card_le_active P p W ε hθ hactive
  have he := capacity_excess P p W T (hc.trans hbound)
  have hs : (∑ d ∈ T, max 0 (capacity P W d-p.threshold)) =
      (∑ d ∈ T, capacity P W d)-(T.card : ℚ)*p.threshold := by
    calc
      _ = ∑ d ∈ T, (capacity P W d-p.threshold) := by
        apply sum_congr rfl
        intro d hd
        exact max_eq_right (by have := (mem_filter.mp hd).2; linarith)
      _ = _ := by simp only [sum_sub_distrib, sum_const, nsmul_eq_mul]
  have hm := mul_le_mul_of_nonneg_right (show (T.card : ℚ) ≤ p.listBound by exact_mod_cast hc)
    p.threshold_nonneg
  rw [← sum_filter]
  change ∑ d ∈ T, capacity P W d ≤ _
  rw [hs] at he
  linarith

private theorem high_assignment (p : ProfileParameters P.backend)
    (σ : Statement P) (W : Oracle P) (c : Coin P) (hb : ¬ rankBad P W c)
    (ε : ℚ) (hε : 0 ≤ ε) (hp : p.columnFloor ≤ ε) :
    ∃ label : ↥(univ.filter fun a : Response P => failure P σ W c a ∧
        ε < fraction P σ W c a) → Label P W,
      Function.Injective label ∧ ∀ a : ↥(univ.filter fun a : Response P =>
        failure P σ W c a ∧ ε < fraction P σ W c a),
        fraction P σ W c a ≤ capacity P W (label a) ∧
        exception P p σ W c (label a) := by
  let A := univ.filter fun a : Response P => failure P σ W c a ∧ ε < fraction P σ W c a
  have hl (a : ↥A) := large_of_fraction P p σ W c a ε hp (mem_filter.mp a.2).2.2
  have hass (a : ↥A) := assign P p σ W c a hb (hl a)
  choose label hlabel using hass
  refine ⟨label,?_,?_⟩
  · intro a b hab
    apply Subtype.ext
    apply response_eq P p σ W c hb (label a) a.1 b.1 (hlabel a).1
      (by simpa only [hab] using (hlabel b).1)
    intro x hx
    rcases mem_insert.mp hx with hx | hx
    · simpa only [hx] using hl a
    · simpa only [mem_singleton.mp hx] using hl b
  · intro a
    exact ⟨(hlabel a).2, exception_of_failure P p σ W c hb (label a) a
      (hlabel a).1 (hl a) (hε.trans_lt (mem_filter.mp a.2).2.2) (mem_filter.mp a.2).2.1⟩

private theorem high_mass_le_systems (p : ProfileParameters P.backend)
    (σ : Statement P) (W : Oracle P) (c : Coin P) (hb : ¬ rankBad P W c)
    (ε : ℚ) (hε : 0 ≤ ε) (hp : p.columnFloor ≤ ε) :
    (∑ a : Response P, if failure P σ W c a ∧ ε < fraction P σ W c a
      then fraction P σ W c a else 0) ≤
      ∑ d : Label P W, indicator (exception P p σ W c d) *
        (if ε < capacity P W d then capacity P W d else 0) := by
  let A := univ.filter fun a : Response P => failure P σ W c a ∧ ε < fraction P σ W c a
  obtain ⟨label,hinj,hlabel⟩ := high_assignment P p σ W c hb ε hε hp
  let weight := fun d : Label P W => indicator (exception P p σ W c d) *
    (if ε < capacity P W d then capacity P W d else 0)
  have hn d : 0 ≤ weight d := by
    apply mul_nonneg (indicator_nonneg _)
    split_ifs
    · unfold capacity; positivity
    · exact le_rfl
  have hw (a : ↥A) : fraction P σ W c a ≤ weight (label a) := by
    have ha := hlabel a
    have hc := (mem_filter.mp a.2).2.2.trans_le ha.1
    simpa only [weight,indicator,if_pos ha.2,if_pos hc,one_mul] using ha.1
  have heq : (∑ a : Response P, if failure P σ W c a ∧ ε < fraction P σ W c a
      then fraction P σ W c a else 0) = ∑ a : ↥A, fraction P σ W c a := by
    rw [← sum_filter]
    exact sum_subtype A (fun _ => Iff.rfl) (fraction P σ W c)
  rw [heq]
  calc
    _ ≤ ∑ a : ↥A, weight (label a) := sum_le_sum (fun a _ => hw a)
    _ = ∑ d ∈ univ.image label, weight d := (sum_image (fun _ _ _ _ h => hinj h)).symm
    _ ≤ ∑ d, weight d := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun d _ _ => hn d)

theorem exception_mean (p : ProfileParameters P.backend)
    (σ : Statement P) (W : Oracle P) (d : Label P W) :
    mean (fun c : Coin P => indicator (exception P p σ W c d)) ≤ 1/(Nat.card P.Carrier : ℚ) :=
  systemExceptions_mean P.backend p σ W d.1.1

/-- Rank failures are charged separately at the parent query. -/
def highMass (σ : Statement P) (W : Oracle P) (ε : ℚ) (c : Coin P) : ℚ :=
  if rankBad P W c then 0 else ∑ a : Response P,
    if failure P σ W c a ∧ ε < fraction P σ W c a then fraction P σ W c a else 0

theorem highMass_nonneg (σ : Statement P) (W : Oracle P) (ε : ℚ) (c : Coin P) :
    0 ≤ highMass P σ W ε c := by
  unfold highMass
  split_ifs
  · exact le_rfl
  · apply sum_nonneg
    intro a _
    split_ifs
    · exact fraction_nonneg P σ W c a
    · exact le_rfl

private theorem extraction_high_mass_le_capacity_of_floor (p : ProfileParameters P.backend)
    (σ : Statement P) (W : Oracle P) (ε : ℚ) (hε : 0 ≤ ε) (hp : p.columnFloor ≤ ε) :
    mean (highMass P σ W ε) ≤
      (1/(Nat.card P.Carrier : ℚ))*
        (∑ d : Label P W, if ε < capacity P W d then capacity P W d else 0) := by
  let high := fun d : Label P W => if ε < capacity P W d then capacity P W d else 0
  have hn d : 0 ≤ high d := by
    dsimp [high]
    split_ifs
    · unfold capacity; positivity
    · exact le_rfl
  have hlocal (c : Coin P) : highMass P σ W ε c ≤
      ∑ d, indicator (exception P p σ W c d)*high d := by
    unfold highMass
    split_ifs with hb
    · exact sum_nonneg (fun d _ => mul_nonneg (indicator_nonneg _) (hn d))
    · exact high_mass_le_systems P p σ W c hb ε hε hp
  calc
    _ ≤ mean (fun c : Coin P => ∑ d, indicator (exception P p σ W c d)*high d) :=
      mean_mono hlocal
    _ = ∑ d, mean (fun c : Coin P => indicator (exception P p σ W c d)*high d) :=
      SystemException.mean_finset_sum univ _
    _ = ∑ d, mean (fun c : Coin P => indicator (exception P p σ W c d))*high d := by
      apply sum_congr rfl
      intro d _
      simpa only [mul_comm] using mean_mul_left (high d)
        (fun c : Coin P => indicator (exception P p σ W c d))
    _ ≤ ∑ d, (1/(Nat.card P.Carrier : ℚ))*high d :=
      sum_le_sum (fun d _ => mul_le_mul_of_nonneg_right (exception_mean P p σ W d) (hn d))
    _ = _ := (mul_sum ..).symm

theorem extraction_high_mass_le_capacity (p : HahnSystemCertificate P.backend)
    (σ : Statement P) (W : Oracle P) (ε : ℚ) (hp : p.error ≤ ε) :
    mean (highMass P σ W ε) ≤
      (1/(Nat.card P.Carrier : ℚ))*
        (∑ d : Label P W, if ε < capacity P W d then capacity P W d else 0) :=
  extraction_high_mass_le_capacity_of_floor P p.toProfileParameters σ W ε
    (p.error_nonneg.trans hp)
    (p.columnFloor_le.trans ((NonrecursiveFS.threshold_le_error P.backend p).trans hp))

theorem extraction_high_mass_mean (p : HahnSystemCertificate P.backend)
    (σ : Statement P) (W : Oracle P) (ε : ℚ) (hp : p.error ≤ ε) :
    mean (highMass P σ W ε) ≤ NonrecursiveFS.highBudget P.backend p := by
  apply (extraction_high_mass_le_capacity P p σ W ε hp).trans
  have h := mul_le_mul_of_nonneg_left (capacity_high_mass P p W ε hp)
    (show (0 : ℚ) ≤ 1/(Nat.card P.Carrier : ℚ) by positivity)
  exact h.trans_eq (by unfold NonrecursiveFS.highBudget; ring)

/-- The high-label budget of the one field. -/
def jointHighBudget (p : HahnSystemCertificate P.backend) : ℚ :=
  (1/(Nat.card P.Carrier : ℚ))*(1-p.threshold+((Nat.card P.Carrier : ℚ)-1)*p.threshold)

theorem jointHighBudget_nonneg (p : HahnSystemCertificate P.backend) :
    0 ≤ jointHighBudget P p := by
  have hq : (1 : ℚ) ≤ Nat.card P.Carrier := by exact_mod_cast Nat.card_pos (α := P.Carrier)
  apply mul_nonneg
  · positivity
  · exact add_nonneg (sub_nonneg.mpr p.threshold_lt_one.le)
      (mul_nonneg (sub_nonneg.mpr hq) p.threshold_nonneg)

theorem extraction_high_mass_mean_joint (p : HahnSystemCertificate P.backend)
    (σ : Statement P) (W : Oracle P) (ε : ℚ) (hp : p.error ≤ ε) :
    mean (highMass P σ W ε) ≤ jointHighBudget P p :=
  (extraction_high_mass_le_capacity P p σ W ε hp).trans
    (mul_le_mul_of_nonneg_left (capacity_high_mass P p W ε hp) (by positivity))

/-- With a bounded active family, the residual baseline is a fixed list-size
multiple of θ, multiplied by the field-exception rate. -/
def activeHighBudget (p : HahnSystemCertificate P.backend) : ℚ :=
  (1/(Nat.card P.Carrier : ℚ))*(1-p.threshold+(p.listBound : ℚ)*p.threshold)

theorem activeHighBudget_nonneg (p : HahnSystemCertificate P.backend) :
    0 ≤ activeHighBudget P p :=
  mul_nonneg (by positivity) (add_nonneg (sub_nonneg.mpr p.threshold_lt_one.le)
    (mul_nonneg (Nat.cast_nonneg _) p.threshold_nonneg))

theorem extraction_high_mass_mean_active (p : HahnSystemCertificate P.backend)
    (σ : Statement P) (W : Oracle P) (ε : ℚ) (hθ : p.threshold ≤ ε)
    (hactive : CodingTheory.UniformFamilyBound n p.columnCutoff (k+2*s-1) p.listBound)
    (hbound : p.listBound ≤ Nat.card P.Carrier) :
    mean (highMass P σ W ε) ≤ activeHighBudget P p := by
  have hp : p.columnFloor ≤ ε := p.columnFloor_le.trans hθ
  apply (extraction_high_mass_le_capacity_of_floor P p.toProfileParameters σ W ε
    (p.threshold_nonneg.trans hθ) hp).trans
  exact mul_le_mul_of_nonneg_left (capacity_high_mass_active P p W ε hθ hactive hbound)
    (by positivity)

theorem rank_mean (p : ProfileParameters P.backend) (W : Oracle P) :
    mean (fun c : Coin P => indicator (rankBad P W c)) ≤ p.rankError :=
  rank_bad_mean P.backend p W

end LfzkV2.Standalone.JointResponse
