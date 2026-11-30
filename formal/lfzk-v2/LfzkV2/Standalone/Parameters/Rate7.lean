import LfzkV2.Standalone.CertifiedProfile
import LfzkV2.Standalone.Parameters.Rate7.Binary512
import RuntimeHahn.Hash
import CodingTheory.ListDecoding.InterleavedJohnson

/-! Certificates for the standalone (one GF(2^128) participant) proof at the
rate-1/7 entries of `zk_tool`'s `RATE7_PROFILES` (n = 7k) with
k = 512, 768, 896, 1024, 1152, 1408, 1536. `zk_tool`'s `standalone` manifest
records the same cutoffs and list caps and checks every budget exactly.

Both lists of each certificate are uniform-family bounds at an agreement
cutoff. From k = 768 on, both cutoffs are the least integers above the
Johnson radius, `⌊√(n·λ)⌋+1` for the active overlap `λ = k+2s-1` and the
binary overlap `λ = k-1`, and the Johnson count bounds both lists. At k = 512
(87 openings) the Johnson cutoffs exceed the opening budget; the active list
reuses the universal `Hash` packing certificate at cutoff 1301, and the
binary list has its own Hahn certificate at cutoff 1311 (`Binary512`).

Every budget is evaluated exactly by the kernel (`decide +kernel`). The ZK
endpoint's public premises `hdeg` (`2t-1 ≤ k`) and `frontierFits`
(`t·(⌈log₂ n⌉+1) ≤ 2^32-1`) are proved here for every profile. -/

noncomputable section
namespace LfzkV2.Standalone.FixedRate.Rate7
open LfzkV2.Current RecursivePolygero
open ParameterBounds Current.ParameterBounds

set_option maxRecDepth 100000

set_option maxHeartbeats 0

/-- The Johnson count in agreement coordinates: `w`-subsets of `Fin n`
meeting pairwise in at most `lam` points. -/
theorem johnson {n w lam : ℕ} (hlam : lam < w) (hw : w ≤ n)
    (hden : 0 < CodingTheory.InterleavedJohnson.denominator n (n-lam) (n-w)) :
    CodingTheory.UniformFamilyBound n w lam
      (CodingTheory.InterleavedJohnson.listBound n (n-lam) (n-w)) := by
  have h := CodingTheory.InterleavedJohnson.uniformFamilyBound_of_denominator_pos
    (n := n) (d := n-lam) (E := n-w) (Nat.sub_le _ _) (by omega) (Nat.sub_le _ _) hden
  rwa [show n-(n-w) = w by omega, show n-(n-lam) = lam by omega] at h

/-- `frontierFits` from a power of two covering the column count. -/
theorem frontierFits_of_le_pow {c : CertifiedProfile} (m : ℕ) (hn : c.n ≤ 2^m)
    (h : c.t*(m+1) ≤ 2^32-1) : c.t*(Nat.clog 2 c.n+1) ≤ 2^32-1 :=
  le_trans (Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.clog_le_of_le_pow hn) 1)) h

/-- k = 512, s = 18, n = 3584, t = 87. Hahn cutoffs: active 1301 (`RuntimeHahn.Hash.packing`), binary 1311 (`Binary512`). -/
def profile512 : CertifiedProfile where
  rate := 7
  k := 512
  s := 18
  n := 3584
  t := 87
  rate_eq := by decide
  activeCutoff := 1301
  activeList := 784573465925695847172202806496161
  binaryCutoff := 1311
  binaryList := 1371807133725
  positive_degree := by decide
  query_pos := by decide
  large_le_active := by decide
  active_le_columns := by decide
  active_list_le_field := by norm_num [Adapter.Mdoc.binaryOrder]
  active_bound := RuntimeHahn.Hash.packing
  binary_candidates := Binary512.family_bound
  binary_overlap_lt := by decide
  threshold_condition := by
    refine ⟨1, by norm_num, by norm_num, ?_⟩
    simp only [DiscreteThreshold.candidate, tail, Nat.choose_eq_fast_choose]
    decide +kernel
  threshold_lt_one := by
    simp only [tail, Nat.choose_eq_fast_choose]
    decide +kernel
  binary_rank_small := by
    simp only [rankError, Adapter.Mdoc.binaryOrder, Nat.choose_eq_fast_choose]
    decide +kernel
  parent_budget_le := by
    simp only [Standalone.ParameterBounds.parentBudget, rankError, tail, Adapter.Mdoc.binaryOrder,
      Nat.choose_eq_fast_choose]
    decide +kernel
  opening_budget_le := by
    simp only [Standalone.ParameterBounds.openingBudget, tail, Adapter.Mdoc.binaryOrder,
      Nat.choose_eq_fast_choose]
    decide +kernel
  fingerprint_budget_le := by
    simp only [Adapter.Mdoc.binaryOrder, Nat.choose_eq_fast_choose]
    decide +kernel

theorem hdeg512 : 2*profile512.t-1 ≤ profile512.k := by decide +kernel

theorem frontierFits512 : profile512.t*(Nat.clog 2 profile512.n+1) ≤ 2^32-1 :=
  frontierFits_of_le_pow 12 (by decide +kernel) (by decide +kernel)

/-- k = 768, s = 26, n = 5376, t = 94. Johnson cutoffs: active 2099 = ⌊√(5376·819)⌋+1, binary 2031 = ⌊√(5376·767)⌋+1. -/
def profile768 : CertifiedProfile where
  rate := 7
  k := 768
  s := 26
  n := 5376
  t := 94
  rate_eq := by decide
  activeCutoff := 2099
  activeList := 2408
  binaryCutoff := 2031
  binaryList := 4330
  positive_degree := by decide
  query_pos := by decide
  large_le_active := by decide
  active_le_columns := by decide
  active_list_le_field := by norm_num [Adapter.Mdoc.binaryOrder]
  active_bound := (johnson (by decide +kernel) (by decide +kernel) (by decide +kernel)).mono (by decide +kernel)
  binary_candidates := (johnson (by decide +kernel) (by decide +kernel) (by decide +kernel)).mono (by decide +kernel)
  binary_overlap_lt := by decide
  threshold_condition := by
    refine ⟨1, by norm_num, by norm_num, ?_⟩
    simp only [DiscreteThreshold.candidate, tail, Nat.choose_eq_fast_choose]
    decide +kernel
  threshold_lt_one := by
    simp only [tail, Nat.choose_eq_fast_choose]
    decide +kernel
  binary_rank_small := by
    simp only [rankError, Adapter.Mdoc.binaryOrder, Nat.choose_eq_fast_choose]
    decide +kernel
  parent_budget_le := by
    simp only [Standalone.ParameterBounds.parentBudget, rankError, tail, Adapter.Mdoc.binaryOrder,
      Nat.choose_eq_fast_choose]
    decide +kernel
  opening_budget_le := by
    simp only [Standalone.ParameterBounds.openingBudget, tail, Adapter.Mdoc.binaryOrder,
      Nat.choose_eq_fast_choose]
    decide +kernel
  fingerprint_budget_le := by
    simp only [Adapter.Mdoc.binaryOrder, Nat.choose_eq_fast_choose]
    decide +kernel

theorem hdeg768 : 2*profile768.t-1 ≤ profile768.k := by decide +kernel

theorem frontierFits768 : profile768.t*(Nat.clog 2 profile768.n+1) ≤ 2^32-1 :=
  frontierFits_of_le_pow 13 (by decide +kernel) (by decide +kernel)

/-- k = 896, s = 31, n = 6272, t = 94. Johnson cutoffs: active 2450 = ⌊√(6272·957)⌋+1, binary 2370 = ⌊√(6272·895)⌋+1. -/
def profile896 : CertifiedProfile where
  rate := 7
  k := 896
  s := 31
  n := 6272
  t := 94
  rate_eq := by decide
  activeCutoff := 2450
  activeList := 47776
  binaryCutoff := 2370
  binaryList := 2673
  positive_degree := by decide
  query_pos := by decide
  large_le_active := by decide
  active_le_columns := by decide
  active_list_le_field := by norm_num [Adapter.Mdoc.binaryOrder]
  active_bound := (johnson (by decide +kernel) (by decide +kernel) (by decide +kernel)).mono (by decide +kernel)
  binary_candidates := (johnson (by decide +kernel) (by decide +kernel) (by decide +kernel)).mono (by decide +kernel)
  binary_overlap_lt := by decide
  threshold_condition := by
    refine ⟨1, by norm_num, by norm_num, ?_⟩
    simp only [DiscreteThreshold.candidate, tail, Nat.choose_eq_fast_choose]
    decide +kernel
  threshold_lt_one := by
    simp only [tail, Nat.choose_eq_fast_choose]
    decide +kernel
  binary_rank_small := by
    simp only [rankError, Adapter.Mdoc.binaryOrder, Nat.choose_eq_fast_choose]
    decide +kernel
  parent_budget_le := by
    simp only [Standalone.ParameterBounds.parentBudget, rankError, tail, Adapter.Mdoc.binaryOrder,
      Nat.choose_eq_fast_choose]
    decide +kernel
  opening_budget_le := by
    simp only [Standalone.ParameterBounds.openingBudget, tail, Adapter.Mdoc.binaryOrder,
      Nat.choose_eq_fast_choose]
    decide +kernel
  fingerprint_budget_le := by
    simp only [Adapter.Mdoc.binaryOrder, Nat.choose_eq_fast_choose]
    decide +kernel

theorem hdeg896 : 2*profile896.t-1 ≤ profile896.k := by decide +kernel

theorem frontierFits896 : profile896.t*(Nat.clog 2 profile896.n+1) ≤ 2^32-1 :=
  frontierFits_of_le_pow 13 (by decide +kernel) (by decide +kernel)

/-- k = 1024, s = 35, n = 7168, t = 94. Johnson cutoffs: active 2800 = ⌊√(7168·1093)⌋+1, binary 2708 = ⌊√(7168·1023)⌋+1. -/
def profile1024 : CertifiedProfile where
  rate := 7
  k := 1024
  s := 35
  n := 7168
  t := 94
  rate_eq := by decide
  activeCutoff := 2800
  activeList := 2276
  binaryCutoff := 2708
  binaryList := 30195
  positive_degree := by decide
  query_pos := by decide
  large_le_active := by decide
  active_le_columns := by decide
  active_list_le_field := by norm_num [Adapter.Mdoc.binaryOrder]
  active_bound := (johnson (by decide +kernel) (by decide +kernel) (by decide +kernel)).mono (by decide +kernel)
  binary_candidates := (johnson (by decide +kernel) (by decide +kernel) (by decide +kernel)).mono (by decide +kernel)
  binary_overlap_lt := by decide
  threshold_condition := by
    refine ⟨1, by norm_num, by norm_num, ?_⟩
    simp only [DiscreteThreshold.candidate, tail, Nat.choose_eq_fast_choose]
    decide +kernel
  threshold_lt_one := by
    simp only [tail, Nat.choose_eq_fast_choose]
    decide +kernel
  binary_rank_small := by
    simp only [rankError, Adapter.Mdoc.binaryOrder, Nat.choose_eq_fast_choose]
    decide +kernel
  parent_budget_le := by
    simp only [Standalone.ParameterBounds.parentBudget, rankError, tail, Adapter.Mdoc.binaryOrder,
      Nat.choose_eq_fast_choose]
    decide +kernel
  opening_budget_le := by
    simp only [Standalone.ParameterBounds.openingBudget, tail, Adapter.Mdoc.binaryOrder,
      Nat.choose_eq_fast_choose]
    decide +kernel
  fingerprint_budget_le := by
    simp only [Adapter.Mdoc.binaryOrder, Nat.choose_eq_fast_choose]
    decide +kernel

theorem hdeg1024 : 2*profile1024.t-1 ≤ profile1024.k := by decide +kernel

theorem frontierFits1024 : profile1024.t*(Nat.clog 2 profile1024.n+1) ≤ 2^32-1 :=
  frontierFits_of_le_pow 13 (by decide +kernel) (by decide +kernel)

/-- k = 1152, s = 39, n = 8064, t = 95. Johnson cutoffs: active 3149 = ⌊√(8064·1229)⌋+1, binary 3047 = ⌊√(8064·1151)⌋+1. -/
def profile1152 : CertifiedProfile where
  rate := 7
  k := 1152
  s := 39
  n := 8064
  t := 95
  rate_eq := by decide
  activeCutoff := 3149
  activeList := 2792
  binaryCutoff := 3047
  binaryList := 6007
  positive_degree := by decide
  query_pos := by decide
  large_le_active := by decide
  active_le_columns := by decide
  active_list_le_field := by norm_num [Adapter.Mdoc.binaryOrder]
  active_bound := (johnson (by decide +kernel) (by decide +kernel) (by decide +kernel)).mono (by decide +kernel)
  binary_candidates := (johnson (by decide +kernel) (by decide +kernel) (by decide +kernel)).mono (by decide +kernel)
  binary_overlap_lt := by decide
  threshold_condition := by
    refine ⟨1, by norm_num, by norm_num, ?_⟩
    simp only [DiscreteThreshold.candidate, tail, Nat.choose_eq_fast_choose]
    decide +kernel
  threshold_lt_one := by
    simp only [tail, Nat.choose_eq_fast_choose]
    decide +kernel
  binary_rank_small := by
    simp only [rankError, Adapter.Mdoc.binaryOrder, Nat.choose_eq_fast_choose]
    decide +kernel
  parent_budget_le := by
    simp only [Standalone.ParameterBounds.parentBudget, rankError, tail, Adapter.Mdoc.binaryOrder,
      Nat.choose_eq_fast_choose]
    decide +kernel
  opening_budget_le := by
    simp only [Standalone.ParameterBounds.openingBudget, tail, Adapter.Mdoc.binaryOrder,
      Nat.choose_eq_fast_choose]
    decide +kernel
  fingerprint_budget_le := by
    simp only [Adapter.Mdoc.binaryOrder, Nat.choose_eq_fast_choose]
    decide +kernel

theorem hdeg1152 : 2*profile1152.t-1 ≤ profile1152.k := by decide +kernel

theorem frontierFits1152 : profile1152.t*(Nat.clog 2 profile1152.n+1) ≤ 2^32-1 :=
  frontierFits_of_le_pow 13 (by decide +kernel) (by decide +kernel)

/-- k = 1408, s = 48, n = 9856, t = 95. Johnson cutoffs: active 3849 = ⌊√(9856·1503)⌋+1, binary 3724 = ⌊√(9856·1407)⌋+1. -/
def profile1408 : CertifiedProfile where
  rate := 7
  k := 1408
  s := 48
  n := 9856
  t := 95
  rate_eq := by decide
  activeCutoff := 3849
  activeList := 18752
  binaryCutoff := 3724
  binaryList := 29128
  positive_degree := by decide
  query_pos := by decide
  large_le_active := by decide
  active_le_columns := by decide
  active_list_le_field := by norm_num [Adapter.Mdoc.binaryOrder]
  active_bound := (johnson (by decide +kernel) (by decide +kernel) (by decide +kernel)).mono (by decide +kernel)
  binary_candidates := (johnson (by decide +kernel) (by decide +kernel) (by decide +kernel)).mono (by decide +kernel)
  binary_overlap_lt := by decide
  threshold_condition := by
    refine ⟨1, by norm_num, by norm_num, ?_⟩
    simp only [DiscreteThreshold.candidate, tail, Nat.choose_eq_fast_choose]
    decide +kernel
  threshold_lt_one := by
    simp only [tail, Nat.choose_eq_fast_choose]
    decide +kernel
  binary_rank_small := by
    simp only [rankError, Adapter.Mdoc.binaryOrder, Nat.choose_eq_fast_choose]
    decide +kernel
  parent_budget_le := by
    simp only [Standalone.ParameterBounds.parentBudget, rankError, tail, Adapter.Mdoc.binaryOrder,
      Nat.choose_eq_fast_choose]
    decide +kernel
  opening_budget_le := by
    simp only [Standalone.ParameterBounds.openingBudget, tail, Adapter.Mdoc.binaryOrder,
      Nat.choose_eq_fast_choose]
    decide +kernel
  fingerprint_budget_le := by
    simp only [Adapter.Mdoc.binaryOrder, Nat.choose_eq_fast_choose]
    decide +kernel

theorem hdeg1408 : 2*profile1408.t-1 ≤ profile1408.k := by decide +kernel

theorem frontierFits1408 : profile1408.t*(Nat.clog 2 profile1408.n+1) ≤ 2^32-1 :=
  frontierFits_of_le_pow 14 (by decide +kernel) (by decide +kernel)

/-- k = 1536, s = 52, n = 10752, t = 95. Johnson cutoffs: active 4198 = ⌊√(10752·1639)⌋+1, binary 4063 = ⌊√(10752·1535)⌋+1. -/
def profile1536 : CertifiedProfile where
  rate := 7
  k := 1536
  s := 52
  n := 10752
  t := 95
  rate_eq := by decide
  activeCutoff := 4198
  activeList := 40701
  binaryCutoff := 4063
  binaryList := 7448
  positive_degree := by decide
  query_pos := by decide
  large_le_active := by decide
  active_le_columns := by decide
  active_list_le_field := by norm_num [Adapter.Mdoc.binaryOrder]
  active_bound := (johnson (by decide +kernel) (by decide +kernel) (by decide +kernel)).mono (by decide +kernel)
  binary_candidates := (johnson (by decide +kernel) (by decide +kernel) (by decide +kernel)).mono (by decide +kernel)
  binary_overlap_lt := by decide
  threshold_condition := by
    refine ⟨1, by norm_num, by norm_num, ?_⟩
    simp only [DiscreteThreshold.candidate, tail, Nat.choose_eq_fast_choose]
    decide +kernel
  threshold_lt_one := by
    simp only [tail, Nat.choose_eq_fast_choose]
    decide +kernel
  binary_rank_small := by
    simp only [rankError, Adapter.Mdoc.binaryOrder, Nat.choose_eq_fast_choose]
    decide +kernel
  parent_budget_le := by
    simp only [Standalone.ParameterBounds.parentBudget, rankError, tail, Adapter.Mdoc.binaryOrder,
      Nat.choose_eq_fast_choose]
    decide +kernel
  opening_budget_le := by
    simp only [Standalone.ParameterBounds.openingBudget, tail, Adapter.Mdoc.binaryOrder,
      Nat.choose_eq_fast_choose]
    decide +kernel
  fingerprint_budget_le := by
    simp only [Adapter.Mdoc.binaryOrder, Nat.choose_eq_fast_choose]
    decide +kernel

theorem hdeg1536 : 2*profile1536.t-1 ≤ profile1536.k := by decide +kernel

theorem frontierFits1536 : profile1536.t*(Nat.clog 2 profile1536.n+1) ≤ 2^32-1 :=
  frontierFits_of_le_pow 14 (by decide +kernel) (by decide +kernel)

/-- The certificates in `zk_tool`'s manifest order. -/
def catalog : List CertifiedProfile :=
  [profile512, profile768, profile896, profile1024, profile1152, profile1408, profile1536]

/-- The catalog's dimensions `(k, s, n, t)`: the `RATE7_PROFILES` entries. -/
theorem catalog_dimensions : catalog.map (fun c => (c.k, c.s, c.n, c.t)) =
    [(512, 18, 3584, 87), (768, 26, 5376, 94), (896, 31, 6272, 94), (1024, 35, 7168, 94),
      (1152, 39, 8064, 95), (1408, 48, 9856, 95), (1536, 52, 10752, 95)] := rfl

end LfzkV2.Standalone.FixedRate.Rate7
