import LfzkV2.Current.Columns

/-! The one-field counterpart of `Current.JointResponse`: the complete
Polygero response of the standalone participant against its opening set.
For the analysis only, the participant's label family is paired with the
trivial family `partner` (every column set, one label), so that the joint-family
counting of `RecursivePolygero.JointFamilies` applies unchanged: a label is a
reduced system with a nonempty associated family, and capacities are
maximized over its actual associated column sets. -/
noncomputable section
namespace LfzkV2.Standalone.JointResponse
open RecursivePolygero LigeroFamily Finset Local Local.Polygero ProfileAnalysis
open scoped Classical

variable {k s n t : ℕ} (P : Joint.Participant k s n t)

abbrev Statement := P.Statement
abbrev Oracle := P.Oracle
abbrev Coin := P.Coin
abbrev Response := P.Response

def good (σ : Statement P) (W : Oracle P) (c : Coin P) (a : Response P) :=
  P.goodColumns σ W c a

def Verify (σ : Statement P) (W : Oracle P) (c : Coin P)
    (a : Response P) (Q : QuerySet n t) : Prop :=
  P.backend.layer.verify σ W c a (P.localQuery Q)

def fraction (σ : Statement P) (W : Oracle P) (c : Coin P) (a : Response P) : ℚ :=
  ((univ.filter (Verify P σ W c a)).card : ℚ) / n.choose t

theorem fraction_nonneg (σ : Statement P) (W : Oracle P) (c : Coin P) (a : Response P) :
    0 ≤ fraction P σ W c a := by unfold fraction; positivity

theorem query_mean (σ : Statement P) (W : Oracle P) (c : Coin P) (a : Response P) :
    mean (fun Q => indicator (Verify P σ W c a Q)) = fraction P σ W c a := by
  rw [mean_indicator, QuerySet.fintype_card]
  rfl

def rankBad (W : Oracle P) (c : Coin P) : Prop := NonrecursiveFS.rankBad P.backend W c

def failure (σ : Statement P) (W : Oracle P) (c : Coin P) (a : Response P) : Prop :=
  scanRecoverAt P.backend σ W c a = none

/-- The trivial analysis partner: one label, associated with every column set. -/
def partner : Unit → Finset (Finset (Fin n)) := fun _ => univ

abbrev Label (W : Oracle P) := JointFamilies.Label (P.associated W) partner

def associated (W : Oracle P) (d : Label P W) :=
  JointFamilies.associated (P.associated W) partner d

def capacity (W : Oracle P) (d : Label P W) : ℚ :=
  ((JointFamilies.capacity (P.associated W) partner d).choose t : ℚ) / n.choose t

def exception (p : ProfileParameters P.backend)
    (σ : Statement P) (W : Oracle P) (c : Coin P) (d : Label P W) : Prop :=
  c ∈ systemExceptions p.positive_degree P.backend.layout σ d.1.1

theorem mem_associated {W : Oracle P} {d : Label P W} {T : Finset (Fin n)} :
    T ∈ associated P W d ↔ T ∈ P.associated W d.1.1 := by
  simp [associated, JointFamilies.associated, partner]

theorem verify_iff (σ : Statement P) (W : Oracle P)
    (c : Coin P) (a : Response P) (Q : QuerySet n t) :
    Verify P σ W c a Q ↔
      globalCheck P.backend.domain P.backend.layout σ c.1 a ∧
      Q.coordinates ⊆ good P σ W c a :=
  P.verify_iff_columns σ W c a Q

theorem fraction_le_columns (σ : Statement P) (W : Oracle P)
    (c : Coin P) (a : Response P) :
    fraction P σ W c a ≤ ((good P σ W c a).card.choose t : ℚ) / n.choose t := by
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast (show (univ.filter (Verify P σ W c a)).card ≤
      (good P σ W c a).card.choose t from by
    rw [← card_queriesWithin]
    apply card_le_card
    intro Q hQ
    exact mem_filter.mpr ⟨mem_univ _, ((verify_iff P σ W c a Q).mp
      (mem_filter.mp hQ).2).2⟩)

theorem global_of_fraction (σ : Statement P) (W : Oracle P)
    (c : Coin P) (a : Response P) (h : 0 < fraction P σ W c a) :
    globalCheck P.backend.domain P.backend.layout σ c.1 a := by
  have hcount : 0 < (univ.filter (Verify P σ W c a)).card := by
    have hh : (0 : ℚ) < (univ.filter (Verify P σ W c a)).card :=
      ((div_pos_iff.mp h).resolve_right (fun hn =>
        (not_lt_of_ge (Nat.cast_nonneg _) hn.1))).1
    exact_mod_cast hh
  obtain ⟨Q,hQ⟩ := card_pos.mp hcount
  exact ((verify_iff P σ W c a Q).mp (mem_filter.mp hQ).2).1

theorem large_of_fraction (p : ProfileParameters P.backend)
    (σ : Statement P) (W : Oracle P) (c : Coin P) (a : Response P)
    (ε : ℚ) (hp : p.columnFloor ≤ ε) (h : ε < fraction P σ W c a) :
    p.largeSize ≤ (good P σ W c a).card := by
  by_contra hsmall
  have hs : (good P σ W c a).card ≤ p.largeSize-1 := by omega
  have hc := div_le_div_of_nonneg_right
    (show ((good P σ W c a).card.choose t : ℚ) ≤ (p.largeSize-1).choose t from by
      exact_mod_cast Nat.choose_le_choose t hs) (show (0 : ℚ) ≤ n.choose t by positivity)
  have hb : (((p.largeSize-1).choose t : ℚ) / n.choose t) ≤ ε := by
    simpa only [ProfileParameters.columnFloor, P.columns, P.openings] using hp
  exact (not_lt_of_ge ((fraction_le_columns P σ W c a).trans (hc.trans hb)) h)

theorem assign (p : ProfileParameters P.backend)
    (σ : Statement P) (W : Oracle P) (c : Coin P) (a : Response P)
    (hb : ¬ rankBad P W c) (hp : p.largeSize ≤ (good P σ W c a).card) :
    ∃ d : Label P W, good P σ W c a ∈ associated P W d ∧
      fraction P σ W c a ≤ capacity P W d := by
  obtain ⟨l,hl⟩ := P.assign_columns p σ W c a hb (good P σ W c a) subset_rfl
    ((le_max_left _ _).trans hp)
  obtain ⟨d,_,hd,hcap⟩ := JointFamilies.common_set (P.associated W) partner
    l () (good P σ W c a) hl (mem_univ _)
  refine ⟨d,hd,(fraction_le_columns P σ W c a).trans ?_⟩
  exact div_le_div_of_nonneg_right (by exact_mod_cast Nat.choose_le_choose t hcap) (by positivity)

/-- Equal labels determine the complete payload. -/
theorem response_eq (p : ProfileParameters P.backend)
    (σ : Statement P) (W : Oracle P) (c : Coin P) (hb : ¬ rankBad P W c)
    (d : Label P W) (a b : Response P)
    (ha : good P σ W c a ∈ associated P W d)
    (hb' : good P σ W c b ∈ associated P W d)
    (hp : ∀ x ∈ ({a,b} : Finset _), p.largeSize ≤ (good P σ W c x).card) : a = b :=
  P.response_eq_of_columns p σ W c hb d.1.1 a b _ _ (mem_associated P |>.mp ha)
    (mem_associated P |>.mp hb') subset_rfl subset_rfl (hp a (by simp)) (hp b (by simp))

theorem exception_of_failure (p : ProfileParameters P.backend)
    (σ : Statement P) (W : Oracle P) (c : Coin P) (hb : ¬ rankBad P W c)
    (d : Label P W) (a : Response P)
    (ha : good P σ W c a ∈ associated P W d)
    (hp : p.largeSize ≤ (good P σ W c a).card)
    (hpos : 0 < fraction P σ W c a) (hf : failure P σ W c a) :
    exception P p σ W c d :=
  P.exception_of_columns p σ W c hb d.1.1 a _ (mem_associated P |>.mp ha) subset_rfl hp
    (global_of_fraction P σ W c a hpos) hf

theorem associated_overlap (hk : 1 ≤ k) (W : Oracle P) (d e : Label P W)
    (T U : Finset (Fin n)) (hT : T ∈ associated P W d) (hU : U ∈ associated P W e)
    (hne : d ≠ e) : (T ∩ U).card ≤ k+2*s-1 :=
  JointFamilies.associated_intersection _ _ (P.associated_overlap hk W)
    (fun r r' _ _ _ _ h => (h (Subsingleton.elim r r')).elim) d e T U hT hU hne

end LfzkV2.Standalone.JointResponse
