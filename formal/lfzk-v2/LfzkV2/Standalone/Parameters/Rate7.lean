import LfzkV2.Standalone.CertifiedProfile
import LfzkV2.Standalone.Parameters.Rate7.Active192
import LfzkV2.Standalone.Parameters.Rate7.Active224
import LfzkV2.Standalone.Parameters.Rate7.Active256
import LfzkV2.Standalone.Parameters.Rate7.Active288
import LfzkV2.Standalone.Parameters.Rate7.Active320
import LfzkV2.Standalone.Parameters.Rate7.Binary192
import LfzkV2.Standalone.Parameters.Rate7.Binary416
import LfzkV2.Standalone.Parameters.Rate7.Binary512
import RuntimeHahn.Hash
import RuntimeHahn.Signature
import CodingTheory.ListDecoding.InterleavedJohnson

/-! Certificates for the standalone (one GF(2^128) participant) proof at every
entry of `zk_tool`'s `RATE7_PROFILES` (n = 7k, k = 192 to 1536). `zk_tool`'s
`standalone` manifest records the same cutoffs and list caps and checks every
budget exactly.

Both lists of each certificate are uniform-family bounds at an agreement
cutoff, for the active overlap `λ = k+2s-1` and the binary overlap `λ = k-1`.
Where the least cutoffs above the Johnson radius, `⌊√(n·λ)⌋+1`, fit the
opening budget, the Johnson count bounds a list. Otherwise it has a Hahn
certificate: the universal `Hash` and `Signature` certificates for the active
lists at k = 512 and k = 416, and the modules `Active{k}` and `Binary{k}`
emitted by `parameters/hahn/generator`.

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

/-- k = 192, s = 7, n = 1344, t = 87. Active list: Hahn (`Active192`) at 514; binary list: Hahn (`Binary192`) at 506. -/
def profile192 : CertifiedProfile where
  rate := 7
  k := 192
  s := 7
  n := 1344
  t := 87
  rate_eq := by decide
  activeCutoff := 514
  activeList := 820963
  binaryCutoff := 506
  binaryList := 5536
  positive_degree := by decide
  query_pos := by decide
  large_le_active := by decide
  active_le_columns := by decide
  active_list_le_field := by norm_num [Adapter.Mdoc.binaryOrder]
  active_bound := Active192.family_bound
  binary_candidates := Binary192.family_bound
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

theorem hdeg192 : 2*profile192.t-1 ≤ profile192.k := by decide +kernel

theorem frontierFits192 : profile192.t*(Nat.clog 2 profile192.n+1) ≤ 2^32-1 :=
  frontierFits_of_le_pow 11 (by decide +kernel) (by decide +kernel)

/-- k = 224, s = 8, n = 1568, t = 88. Active list: Hahn (`Active224`) at 601; binary list: Johnson at 593. -/
def profile224 : CertifiedProfile where
  rate := 7
  k := 224
  s := 8
  n := 1568
  t := 88
  rate_eq := by decide
  activeCutoff := 601
  activeList := 384626
  binaryCutoff := 593
  binaryList := 292
  positive_degree := by decide
  query_pos := by decide
  large_le_active := by decide
  active_le_columns := by decide
  active_list_le_field := by norm_num [Adapter.Mdoc.binaryOrder]
  active_bound := Active224.family_bound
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

theorem hdeg224 : 2*profile224.t-1 ≤ profile224.k := by decide +kernel

theorem frontierFits224 : profile224.t*(Nat.clog 2 profile224.n+1) ≤ 2^32-1 :=
  frontierFits_of_le_pow 11 (by decide +kernel) (by decide +kernel)

/-- k = 256, s = 9, n = 1792, t = 89. Active list: Hahn (`Active256`) at 690; binary list: Johnson at 681. -/
def profile256 : CertifiedProfile where
  rate := 7
  k := 256
  s := 9
  n := 1792
  t := 89
  rate_eq := by decide
  activeCutoff := 690
  activeList := 122994
  binaryCutoff := 681
  binaryList := 112
  positive_degree := by decide
  query_pos := by decide
  large_le_active := by decide
  active_le_columns := by decide
  active_list_le_field := by norm_num [Adapter.Mdoc.binaryOrder]
  active_bound := Active256.family_bound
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

theorem hdeg256 : 2*profile256.t-1 ≤ profile256.k := by decide +kernel

theorem frontierFits256 : profile256.t*(Nat.clog 2 profile256.n+1) ≤ 2^32-1 :=
  frontierFits_of_le_pow 11 (by decide +kernel) (by decide +kernel)

/-- k = 288, s = 10, n = 2016, t = 90. Active list: Hahn (`Active288`) at 782; binary list: Johnson at 771. -/
def profile288 : CertifiedProfile where
  rate := 7
  k := 288
  s := 10
  n := 2016
  t := 90
  rate_eq := by decide
  activeCutoff := 782
  activeList := 39457
  binaryCutoff := 771
  binaryList := 61
  positive_degree := by decide
  query_pos := by decide
  large_le_active := by decide
  active_le_columns := by decide
  active_list_le_field := by norm_num [Adapter.Mdoc.binaryOrder]
  active_bound := Active288.family_bound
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

theorem hdeg288 : 2*profile288.t-1 ≤ profile288.k := by decide +kernel

theorem frontierFits288 : profile288.t*(Nat.clog 2 profile288.n+1) ≤ 2^32-1 :=
  frontierFits_of_le_pow 11 (by decide +kernel) (by decide +kernel)

/-- k = 320, s = 11, n = 2240, t = 90. Active list: Hahn (`Active320`) at 865; binary list: Johnson at 854. -/
def profile320 : CertifiedProfile where
  rate := 7
  k := 320
  s := 11
  n := 2240
  t := 90
  rate_eq := by decide
  activeCutoff := 865
  activeList := 112488
  binaryCutoff := 854
  binaryList := 81
  positive_degree := by decide
  query_pos := by decide
  large_le_active := by decide
  active_le_columns := by decide
  active_list_le_field := by norm_num [Adapter.Mdoc.binaryOrder]
  active_bound := Active320.family_bound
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

theorem hdeg320 : 2*profile320.t-1 ≤ profile320.k := by decide +kernel

theorem frontierFits320 : profile320.t*(Nat.clog 2 profile320.n+1) ≤ 2^32-1 :=
  frontierFits_of_le_pow 12 (by decide +kernel) (by decide +kernel)

/-- k = 352, s = 12, n = 2464, t = 91. Active list: Johnson at 962; binary list: Johnson at 930. -/
def profile352 : CertifiedProfile where
  rate := 7
  k := 352
  s := 12
  n := 2464
  t := 91
  rate_eq := by decide
  activeCutoff := 962
  activeList := 1001
  binaryCutoff := 930
  binaryList := 39629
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

theorem hdeg352 : 2*profile352.t-1 ≤ profile352.k := by decide +kernel

theorem frontierFits352 : profile352.t*(Nat.clog 2 profile352.n+1) ≤ 2^32-1 :=
  frontierFits_of_le_pow 12 (by decide +kernel) (by decide +kernel)

/-- k = 384, s = 13, n = 2688, t = 91. Active list: Johnson at 1049; binary list: Johnson at 1015. -/
def profile384 : CertifiedProfile where
  rate := 7
  k := 384
  s := 13
  n := 2688
  t := 91
  rate_eq := by decide
  activeCutoff := 1049
  activeList := 1704
  binaryCutoff := 1015
  binaryList := 2356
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

theorem hdeg384 : 2*profile384.t-1 ≤ profile384.k := by decide +kernel

theorem frontierFits384 : profile384.t*(Nat.clog 2 profile384.n+1) ≤ 2^32-1 :=
  frontierFits_of_le_pow 12 (by decide +kernel) (by decide +kernel)

/-- k = 416, s = 15, n = 2912, t = 86. Active list: `RuntimeHahn.Signature` at 1050; binary list: Hahn (`Binary416`) at 1058. -/
def profile416 : CertifiedProfile where
  rate := 7
  k := 416
  s := 15
  n := 2912
  t := 86
  rate_eq := by decide
  activeCutoff := 1050
  activeList := 35399303759672813850417310351178
  binaryCutoff := 1058
  binaryList := 26778931002946
  positive_degree := by decide
  query_pos := by decide
  large_le_active := by decide
  active_le_columns := by decide
  active_list_le_field := by norm_num [Adapter.Mdoc.binaryOrder]
  active_bound := RuntimeHahn.Signature.packing
  binary_candidates := Binary416.family_bound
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

theorem hdeg416 : 2*profile416.t-1 ≤ profile416.k := by decide +kernel

theorem frontierFits416 : profile416.t*(Nat.clog 2 profile416.n+1) ≤ 2^32-1 :=
  frontierFits_of_le_pow 12 (by decide +kernel) (by decide +kernel)

/-- k = 448, s = 16, n = 3136, t = 92. Active list: Johnson at 1226; binary list: Johnson at 1184. -/
def profile448 : CertifiedProfile where
  rate := 7
  k := 448
  s := 16
  n := 3136
  t := 92
  rate_eq := by decide
  activeCutoff := 1226
  activeList := 2513
  binaryCutoff := 1184
  binaryList := 36113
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

theorem hdeg448 : 2*profile448.t-1 ≤ profile448.k := by decide +kernel

theorem frontierFits448 : profile448.t*(Nat.clog 2 profile448.n+1) ≤ 2^32-1 :=
  frontierFits_of_le_pow 12 (by decide +kernel) (by decide +kernel)

/-- k = 480, s = 17, n = 3360, t = 92. Active list: Johnson at 1313; binary list: Johnson at 1269. -/
def profile480 : CertifiedProfile where
  rate := 7
  k := 480
  s := 17
  n := 3360
  t := 92
  rate_eq := by decide
  activeCutoff := 1313
  activeList := 9301
  binaryCutoff := 1269
  binaryList := 2882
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

theorem hdeg480 : 2*profile480.t-1 ≤ profile480.k := by decide +kernel

theorem frontierFits480 : profile480.t*(Nat.clog 2 profile480.n+1) ≤ 2^32-1 :=
  frontierFits_of_le_pow 12 (by decide +kernel) (by decide +kernel)

/-- k = 512, s = 18, n = 3584, t = 87. Active list: `RuntimeHahn.Hash` at 1301; binary list: Hahn (`Binary512`) at 1311. -/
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

/-- k = 640, s = 22, n = 4480, t = 93. Active list: Johnson at 1750; binary list: Johnson at 1692. -/
def profile640 : CertifiedProfile where
  rate := 7
  k := 640
  s := 22
  n := 4480
  t := 93
  rate_eq := by decide
  activeCutoff := 1750
  activeList := 1797
  binaryCutoff := 1692
  binaryList := 32760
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

theorem hdeg640 : 2*profile640.t-1 ≤ profile640.k := by decide +kernel

theorem frontierFits640 : profile640.t*(Nat.clog 2 profile640.n+1) ≤ 2^32-1 :=
  frontierFits_of_le_pow 13 (by decide +kernel) (by decide +kernel)

/-- k = 768, s = 26, n = 5376, t = 94. Active list: Johnson at 2099; binary list: Johnson at 2031. -/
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

/-- k = 896, s = 31, n = 6272, t = 94. Active list: Johnson at 2450; binary list: Johnson at 2370. -/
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

/-- k = 1024, s = 35, n = 7168, t = 94. Active list: Johnson at 2800; binary list: Johnson at 2708. -/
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

/-- k = 1152, s = 39, n = 8064, t = 95. Active list: Johnson at 3149; binary list: Johnson at 3047. -/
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

/-- k = 1280, s = 44, n = 8960, t = 95. Active list: Johnson at 3500; binary list: Johnson at 3386. -/
def profile1280 : CertifiedProfile where
  rate := 7
  k := 1280
  s := 44
  n := 8960
  t := 95
  rate_eq := by decide
  activeCutoff := 3500
  activeList := 11376
  binaryCutoff := 3386
  binaryList := 3661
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

theorem hdeg1280 : 2*profile1280.t-1 ≤ profile1280.k := by decide +kernel

theorem frontierFits1280 : profile1280.t*(Nat.clog 2 profile1280.n+1) ≤ 2^32-1 :=
  frontierFits_of_le_pow 14 (by decide +kernel) (by decide +kernel)

/-- k = 1408, s = 48, n = 9856, t = 95. Active list: Johnson at 3849; binary list: Johnson at 3724. -/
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

/-- k = 1536, s = 52, n = 10752, t = 95. Active list: Johnson at 4198; binary list: Johnson at 4063. -/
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

/-- The certificates in `zk_tool`'s manifest order, one per `RATE7_PROFILES` entry. -/
def catalog : List CertifiedProfile :=
  [profile192, profile224, profile256, profile288, profile320, profile352, profile384,
    profile416, profile448, profile480, profile512, profile640, profile768, profile896,
    profile1024, profile1152, profile1280, profile1408, profile1536]

/-- The catalog's dimensions `(k, s, n, t)`: the `RATE7_PROFILES` entries. -/
theorem catalog_dimensions : catalog.map (fun c => (c.k, c.s, c.n, c.t)) =
    [(192, 7, 1344, 87), (224, 8, 1568, 88), (256, 9, 1792, 89), (288, 10, 2016, 90), (320, 11,
      2240, 90), (352, 12, 2464, 91), (384, 13, 2688, 91), (416, 15, 2912, 86), (448, 16, 3136,
      92), (480, 17, 3360, 92), (512, 18, 3584, 87), (640, 22, 4480, 93), (768, 26, 5376, 94),
      (896, 31, 6272, 94), (1024, 35, 7168, 94), (1152, 39, 8064, 95), (1280, 44, 8960, 95),
      (1408, 48, 9856, 95), (1536, 52, 10752, 95)] := rfl

end LfzkV2.Standalone.FixedRate.Rate7
