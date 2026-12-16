import LfzkV2.Standalone.JointMass
import TranscriptV2.SharedCharging

/-! Raw-answer budgets for the standalone backend (`Current.JointBudgets` for one field). Balanced decoders express the
ideal sampling model; the correspondence with the XOF rejection sampler is
separate. Both complete payloads belong to the child-query index. -/
noncomputable section
namespace LfzkV2.Standalone.JointResponse
open RecursivePolygero LigeroFamily Finset ProfileAnalysis
open scoped Classical

variable {k s n t : ℕ} (P : Joint.Participant k s n t)

section Budgets
variable {C : Type} [Fintype C] [Nonempty C]
variable [DecidableEq (Coin P)]
variable (decodeCoin : C → Coin P) (decodeQuery : C → QuerySet n t)
variable (kCoin kQuery : ℕ)
variable (hcoin : ∀ coin, (univ.filter fun a : C => decodeCoin a = coin).card ≤ kCoin)
variable (hquery : ∀ Q, (univ.filter fun b : C => decodeQuery b = Q).card ≤ kQuery)
variable (hkCoin : kCoin*Fintype.card (Coin P) ≤ Fintype.card C)
variable (hkQuery : kQuery*Fintype.card (QuerySet n t) ≤ Fintype.card C)
variable (σ : Statement P) (W : Oracle P)

omit [Nonempty C] [DecidableEq (Coin P)] in
include kQuery hquery hkQuery in
theorem outside_raw_le (c : Coin P) (a : Response P) (cutoff : ℕ) :
    (∑ b : C, indicator (Verify P σ W c a (decodeQuery b) ∧
      NonrecursiveFS.decodedOutsideList P.backend σ W c a cutoff)) ≤
      Fintype.card C * (((cutoff+s-1).choose t : ℚ)/n.choose t) :=
  P.outside_query_raw_le decodeQuery kQuery hquery hkQuery σ W c a cutoff

omit [Nonempty C] [DecidableEq (Coin P)] in
include kQuery hquery hkQuery in
theorem query_raw_le (c : Coin P) (a : Response P) :
    (∑ b : C, indicator (Verify P σ W c a (decodeQuery b))) ≤
      Fintype.card C * fraction P σ W c a := by
  letI : Nonempty (QuerySet n t) := QuerySet.nonempty
    (by simpa only [P.columns, P.openings] using P.backend.query_le)
  exact NonrecursiveFS.balanced_sum_le decodeQuery kQuery hquery hkQuery
    (fun Q => indicator (Verify P σ W c a Q)) (fun _ => indicator_nonneg _)
    (fraction P σ W c a) (fraction_nonneg P σ W c a) (query_mean P σ W c a).le

omit [Nonempty C] [DecidableEq (Coin P)] in
include kQuery hquery hkQuery in
theorem low_raw_le (c : Coin P) (a : Response P) (ε : ℚ) (hε : 0 ≤ ε) :
    (∑ b : C, indicator (¬ rankBad P W c ∧ ¬ ε < fraction P σ W c a ∧
      Verify P σ W c a (decodeQuery b) ∧ failure P σ W c a)) ≤ Fintype.card C * ε := by
  by_cases hh : ε < fraction P σ W c a
  · simp only [hh, not_true_eq_false, false_and, and_false, indicator, if_false, sum_const_zero]
    exact mul_nonneg (Nat.cast_nonneg _) hε
  · apply le_trans _ ((query_raw_le P decodeQuery kQuery hquery hkQuery σ W c a).trans
      (mul_le_mul_of_nonneg_left (le_of_not_gt hh) (by positivity)))
    exact sum_le_sum (fun b _ => indicator_mono (fun h => h.2.2.1))

omit [Nonempty C] in
include kCoin hcoin hkCoin in
theorem rank_raw_le (p : ProfileParameters P.backend) :
    (∑ a : C, indicator (rankBad P W (decodeCoin a))) ≤
      Fintype.card C * p.rankError :=
  NonrecursiveFS.balanced_sum_le decodeCoin kCoin hcoin hkCoin
    (fun c => indicator (rankBad P W c)) (fun _ => indicator_nonneg _)
    p.rankError (by unfold ProfileParameters.rankError; positivity)
    (rank_mean P p W)

include kCoin kQuery hcoin hquery hkCoin hkQuery in
private theorem high_raw_le_of_mean (ε budget : ℚ) (hbudget : 0 ≤ budget)
    (hmean : mean (highMass P σ W ε) ≤ budget) :
    (∑ payload : Response P, ∑ a : C, ∑ b : C,
      indicator (¬ rankBad P W (decodeCoin a) ∧ ε < fraction P σ W (decodeCoin a) payload ∧
        Verify P σ W (decodeCoin a) payload (decodeQuery b) ∧
        failure P σ W (decodeCoin a) payload)) ≤ (Fintype.card C : ℚ)^2*budget := by
  have haverage := NonrecursiveFS.balanced_sum_le decodeCoin kCoin hcoin hkCoin
    (highMass P σ W ε) (highMass_nonneg P σ W ε) budget hbudget hmean
  have hlocal (a : C) : (∑ payload : Response P, ∑ b : C,
      indicator (¬ rankBad P W (decodeCoin a) ∧ ε < fraction P σ W (decodeCoin a) payload ∧
        Verify P σ W (decodeCoin a) payload (decodeQuery b) ∧
        failure P σ W (decodeCoin a) payload)) ≤
      Fintype.card C * highMass P σ W ε (decodeCoin a) := by
    by_cases hb : rankBad P W (decodeCoin a)
    · simp [hb, highMass, indicator]
    · simp only [highMass, hb, if_false, not_false_eq_true, true_and, mul_sum]
      apply sum_le_sum
      intro payload _
      by_cases hf : failure P σ W (decodeCoin a) payload
      · by_cases hh : ε < fraction P σ W (decodeCoin a) payload
        · simpa only [hf, hh, true_and, and_true, if_true] using
            query_raw_le P decodeQuery kQuery hquery hkQuery σ W (decodeCoin a) payload
        · simp [hh, indicator]
      · simp [hf, indicator]
  calc
    _ = ∑ a : C, ∑ payload : Response P, ∑ b : C,
        indicator (¬ rankBad P W (decodeCoin a) ∧ ε < fraction P σ W (decodeCoin a) payload ∧
          Verify P σ W (decodeCoin a) payload (decodeQuery b) ∧
          failure P σ W (decodeCoin a) payload) := sum_comm
    _ ≤ ∑ a : C, Fintype.card C * highMass P σ W ε (decodeCoin a) :=
      sum_le_sum (fun a _ => hlocal a)
    _ = Fintype.card C * ∑ a : C, highMass P σ W ε (decodeCoin a) := (mul_sum ..).symm
    _ ≤ _ := by
      have h := mul_le_mul_of_nonneg_left haverage (show (0 : ℚ) ≤ Fintype.card C by positivity)
      simpa only [pow_two, mul_assoc] using h

include kCoin kQuery hcoin hquery hkCoin hkQuery in
theorem high_raw_le (p : HahnSystemCertificate P.backend)
    (ε : ℚ) (hp : p.error ≤ ε) :
    (∑ payload : Response P, ∑ a : C, ∑ b : C,
      indicator (¬ rankBad P W (decodeCoin a) ∧ ε < fraction P σ W (decodeCoin a) payload ∧
        Verify P σ W (decodeCoin a) payload (decodeQuery b) ∧
        failure P σ W (decodeCoin a) payload)) ≤
      (Fintype.card C : ℚ)^2 *
        NonrecursiveFS.highBudget P.backend p :=
  high_raw_le_of_mean P decodeCoin decodeQuery kCoin kQuery hcoin hquery hkCoin hkQuery σ W ε _
    (NonrecursiveFS.highBudget_nonneg P.backend p)
    (extraction_high_mass_mean P p σ W ε hp)

include kCoin kQuery hcoin hquery hkCoin hkQuery in
/-- The shared geometric mass controls the full response pair even when
one participant's carrier is much larger than the other's. -/
theorem high_raw_le_joint (p : HahnSystemCertificate P.backend)
    (ε : ℚ) (hp : p.error ≤ ε) :
    (∑ payload : Response P, ∑ a : C, ∑ b : C,
      indicator (¬ rankBad P W (decodeCoin a) ∧ ε < fraction P σ W (decodeCoin a) payload ∧
        Verify P σ W (decodeCoin a) payload (decodeQuery b) ∧
        failure P σ W (decodeCoin a) payload)) ≤
      (Fintype.card C : ℚ)^2*jointHighBudget P p :=
  high_raw_le_of_mean P decodeCoin decodeQuery kCoin kQuery hcoin hquery hkCoin hkQuery σ W ε _
    (jointHighBudget_nonneg P p) (extraction_high_mass_mean_joint P p σ W ε hp)

include kCoin kQuery hcoin hquery hkCoin hkQuery in
/-- A genuine active-family certificate permits the geometric threshold
itself as the low/high split. There is no field-error `1/q` addition here. -/
theorem high_raw_le_active (p : HahnSystemCertificate P.backend)
    (ε : ℚ) (hθ : p.threshold ≤ ε)
    (hactive : CodingTheory.UniformFamilyBound n p.columnCutoff (k+2*s-1) p.listBound)
    (hbound : p.listBound ≤ Nat.card P.Carrier) :
    (∑ payload : Response P, ∑ a : C, ∑ b : C,
      indicator (¬ rankBad P W (decodeCoin a) ∧ ε < fraction P σ W (decodeCoin a) payload ∧
        Verify P σ W (decodeCoin a) payload (decodeQuery b) ∧
        failure P σ W (decodeCoin a) payload)) ≤
      (Fintype.card C : ℚ)^2*activeHighBudget P p :=
  high_raw_le_of_mean P decodeCoin decodeQuery kCoin kQuery hcoin hquery hkCoin hkQuery σ W ε _
    (activeHighBudget_nonneg P p)
    (extraction_high_mass_mean_active P p σ W ε hθ hactive hbound)

omit [Nonempty C] [DecidableEq (Coin P)] in
private theorem linked_high_raw_le_of_raw {Link : Type} [Fintype Link]
    (ε budget : ℚ)
    (hraw : (∑ payload : Response P, ∑ a : C, ∑ b : C,
      indicator (¬ rankBad P W (decodeCoin a) ∧ ε < fraction P σ W (decodeCoin a) payload ∧
        Verify P σ W (decodeCoin a) payload (decodeQuery b) ∧
        failure P σ W (decodeCoin a) payload)) ≤ (Fintype.card C : ℚ)^2*budget) :
    (∑ payload : Link × Response P, ∑ a : Link × C, ∑ b : Link × C,
      if a.1 = payload.1 then
        indicator (¬ rankBad P W (decodeCoin a.2) ∧ ε < fraction P σ W (decodeCoin a.2) payload.2 ∧
          Verify P σ W (decodeCoin a.2) payload.2 (decodeQuery b.2) ∧
          failure P σ W (decodeCoin a.2) payload.2) else 0) ≤
      (Fintype.card (Link × C) : ℚ)^2*budget := by
  rw [TranscriptV2.feedback_sum (Link := Link)
    (fun (payload : Response P) (a b : C) => indicator
      (¬ rankBad P W (decodeCoin a) ∧ ε < fraction P σ W (decodeCoin a) payload ∧
        Verify P σ W (decodeCoin a) payload (decodeQuery b) ∧ failure P σ W (decodeCoin a) payload))]
  have h := mul_le_mul_of_nonneg_left hraw
    (show (0 : ℚ) ≤ (Fintype.card Link : ℚ)^2 by positivity)
  simpa only [Fintype.card_prod, Nat.cast_mul, mul_pow, mul_assoc] using h

include kCoin kQuery hcoin hquery hkCoin hkQuery in
theorem linked_high_raw_le {Link : Type} [Fintype Link]
    (p : HahnSystemCertificate P.backend)
    (ε : ℚ) (hp : p.error ≤ ε) :
    (∑ payload : Link × Response P, ∑ a : Link × C, ∑ b : Link × C,
      if a.1 = payload.1 then
        indicator (¬ rankBad P W (decodeCoin a.2) ∧ ε < fraction P σ W (decodeCoin a.2) payload.2 ∧
          Verify P σ W (decodeCoin a.2) payload.2 (decodeQuery b.2) ∧
          failure P σ W (decodeCoin a.2) payload.2) else 0) ≤
      (Fintype.card (Link × C) : ℚ)^2 *
        NonrecursiveFS.highBudget P.backend p :=
  linked_high_raw_le_of_raw P decodeCoin decodeQuery σ W ε _
    (high_raw_le P decodeCoin decodeQuery kCoin kQuery hcoin hquery hkCoin hkQuery σ W p ε hp)

include kCoin kQuery hcoin hquery hkCoin hkQuery in
/-- Link feedback leaves the refined joint coefficient unchanged. The sum
still indexes both complete payloads and each claimed parent link. -/
theorem linked_high_raw_le_joint {Link : Type} [Fintype Link]
    (p : HahnSystemCertificate P.backend)
    (ε : ℚ) (hp : p.error ≤ ε) :
    (∑ payload : Link × Response P, ∑ a : Link × C, ∑ b : Link × C,
      if a.1 = payload.1 then
        indicator (¬ rankBad P W (decodeCoin a.2) ∧ ε < fraction P σ W (decodeCoin a.2) payload.2 ∧
          Verify P σ W (decodeCoin a.2) payload.2 (decodeQuery b.2) ∧
          failure P σ W (decodeCoin a.2) payload.2) else 0) ≤
      (Fintype.card (Link × C) : ℚ)^2*jointHighBudget P p :=
  linked_high_raw_le_of_raw P decodeCoin decodeQuery σ W ε _
    (high_raw_le_joint P decodeCoin decodeQuery kCoin kQuery hcoin hquery hkCoin hkQuery σ W p ε hp)

include kCoin kQuery hcoin hquery hkCoin hkQuery in
theorem linked_high_raw_le_active {Link : Type} [Fintype Link]
    (p : HahnSystemCertificate P.backend)
    (ε : ℚ) (hθ : p.threshold ≤ ε)
    (hactive : CodingTheory.UniformFamilyBound n p.columnCutoff (k+2*s-1) p.listBound)
    (hbound : p.listBound ≤ Nat.card P.Carrier) :
    (∑ payload : Link × Response P, ∑ a : Link × C, ∑ b : Link × C,
      if a.1 = payload.1 then
        indicator (¬ rankBad P W (decodeCoin a.2) ∧ ε < fraction P σ W (decodeCoin a.2) payload.2 ∧
          Verify P σ W (decodeCoin a.2) payload.2 (decodeQuery b.2) ∧
          failure P σ W (decodeCoin a.2) payload.2) else 0) ≤
      (Fintype.card (Link × C) : ℚ)^2*activeHighBudget P p :=
  linked_high_raw_le_of_raw P decodeCoin decodeQuery σ W ε _
    (high_raw_le_active P decodeCoin decodeQuery kCoin kQuery hcoin hquery hkCoin hkQuery σ W p ε hθ hactive hbound)

end Budgets
end LfzkV2.Standalone.JointResponse
