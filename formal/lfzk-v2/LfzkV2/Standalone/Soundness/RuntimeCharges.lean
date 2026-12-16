import LfzkV2.Standalone.RoleBudgets
import LfzkV2.Standalone.RuntimeAdaptiveCharges

/-! One shared local maximum for adaptively parsed application statements
and the adjacent joint backend. Public values are fixed by each query's own
prefix; no fixed-public probability union is used. -/
noncomputable section
namespace LfzkV2.Standalone.Soundness.RuntimeCharges
open LfzkV2.Current
open Current.Application (FieldBackend FieldBackend.participant FieldBackend.indexed)
open Standalone.Application Standalone.ApplicationSetup Standalone.ApplicationOracle RecursivePolygero ProfileAnalysis Finset
open scoped Classical

variable {g : Standalone.Geometry} {F' : Type} {Base Key C B Salt : Type}
variable [Field B] [Fintype B] [DecidableEq B] [Algebra (ZMod 2) B] [Fintype C]
variable {k s n t : ℕ}
variable {binary : BinaryPublic B}
variable {P : FieldBackend B k s n t}
variable {cfg : RuntimeVerifier.Public (g := g) binary P (F' := F')
  (Base := Base) (Key := Key) (C := C) (Salt := Salt)}
variable {S : RuntimeSource.Source (g := g) (F' := F') (Base := Base)
  (Key := Key) (C := C) binary (Oracle := JointResponse.Oracle (RuntimeVerifier.first binary P cfg).participant)} {L : ℕ}
variable (laws : RuntimeSource.SamplerLaws binary P cfg S)
variable (readers : RuntimeAdaptiveCharges.Readers (g := g) (F' := F')
  (Base := Base) (Key := Key) (C := C) binary)
variable (encode : JointResponse.Response (RuntimeVerifier.first binary P cfg).participant → (RuntimeVerifier.Block (g := g) (F' := F') (Base := Base)))
variable (derive : (BackendQueries.Parent g.roles Key (RuntimeVerifier.Block (g := g) (F' := F') (Base := Base)) Digest g.batchingIndex) → (Fin g.batchingIndex.val → C) → JointResponse.Statement (RuntimeVerifier.first binary P cfg).participant)
variable (decodeCoin : C → JointResponse.Coin (RuntimeVerifier.first binary P cfg).participant)
variable (decodeQuery : C → LigeroFamily.QuerySet n t)
variable (cutoff : ℕ) (ε : ℚ)

def single (point : (RuntimeVerifier.Point (g := g) (F' := F') (Base := Base) (Key := Key))) (H : (RuntimeVerifier.Point (g := g) (F' := F') (Base := Base) (Key := Key)) → Digest × C) (answer : Digest × C) : ℚ :=
  RuntimeAdaptiveCharges.single S laws readers point H answer + BackendOracle.single (RuntimeVerifier.first binary P cfg).participant g.batchingIndex_next encode derive
    S.oracle decodeCoin decodeQuery cutoff ε point H answer

def pair (parent : (BackendQueries.Parent g.roles Key (RuntimeVerifier.Block (g := g) (F' := F') (Base := Base)) Digest g.batchingIndex)) (response : (Digest × JointResponse.Response (RuntimeVerifier.first binary P cfg).participant)) (H : (RuntimeVerifier.Point (g := g) (F' := F') (Base := Base) (Key := Key)) → Digest × C)
    (a b : Digest × C) : ℚ :=
  BackendFS.high (RuntimeVerifier.first binary P cfg).participant derive S.oracle decodeCoin decodeQuery ε parent response H a b

def budget (pc : ProfileParameters (RuntimeVerifier.first binary P cfg).participant.backend)
    (point : (RuntimeVerifier.Point (g := g) (F' := F') (Base := Base) (Key := Key))) : ℚ :=
  RuntimeAdaptiveCharges.budget (B := B) L point + BackendOracle.singleBudget (RuntimeVerifier.first binary P cfg).participant g.batchingIndex_next encode
    (pc.rankError) (RoleBudgets.openingBudget (s := s) (n := n) (t := t) cutoff ε) point

theorem single_nonneg (point : (RuntimeVerifier.Point (g := g) (F' := F') (Base := Base) (Key := Key))) (H : (RuntimeVerifier.Point (g := g) (F' := F') (Base := Base) (Key := Key)) → Digest × C) (answer : Digest × C) :
    0 ≤ single laws readers encode derive decodeCoin decodeQuery cutoff ε point H answer :=
  add_nonneg (RuntimeAdaptiveCharges.single_nonneg S laws readers point H answer)
    (BackendOracle.single_nonneg (RuntimeVerifier.first binary P cfg).participant g.batchingIndex_next encode derive S.oracle
      decodeCoin decodeQuery cutoff ε point H answer)

theorem single_off (hencode : Function.Injective encode) (point : (RuntimeVerifier.Point (g := g) (F' := F') (Base := Base) (Key := Key))) (H H' : (RuntimeVerifier.Point (g := g) (F' := F') (Base := Base) (Key := Key)) → Digest × C)
    (h : Bcs.TotalOracle.AgreeOff point H H') (answer : Digest × C) :
    single laws readers encode derive decodeCoin decodeQuery cutoff ε point H answer =
      single laws readers encode derive decodeCoin decodeQuery cutoff ε point H' answer := by
  unfold single
  rw [RuntimeAdaptiveCharges.single_off S laws readers point H H' h answer,
    BackendOracle.single_off (RuntimeVerifier.first binary P cfg).participant g.batchingIndex_next encode hencode derive S.oracle
      decodeCoin decodeQuery cutoff ε S.oracle_off point H H' h answer]

omit [Fintype C] in
theorem pair_nonneg (parent : (BackendQueries.Parent g.roles Key (RuntimeVerifier.Block (g := g) (F' := F') (Base := Base)) Digest g.batchingIndex)) (response : (Digest × JointResponse.Response (RuntimeVerifier.first binary P cfg).participant)) (H : (RuntimeVerifier.Point (g := g) (F' := F') (Base := Base) (Key := Key)) → Digest × C)
    (a b : Digest × C) : 0 ≤ pair (S := S) derive decodeCoin decodeQuery ε parent response H a b :=
  BackendFS.high_nonneg (RuntimeVerifier.first binary P cfg).participant derive S.oracle decodeCoin decodeQuery ε parent response H a b

omit [Fintype C] in
theorem pair_off (parent : (BackendQueries.Parent g.roles Key (RuntimeVerifier.Block (g := g) (F' := F') (Base := Base)) Digest g.batchingIndex)) (response : (Digest × JointResponse.Response (RuntimeVerifier.first binary P cfg).participant)) (H H' : (RuntimeVerifier.Point (g := g) (F' := F') (Base := Base) (Key := Key)) → Digest × C)
    (h : ∀ z, z ≠ parent.point → z ≠ parent.child g.batchingIndex_next encode response → H z = H' z)
    (a b : Digest × C) :
    pair (S := S) derive decodeCoin decodeQuery ε parent response H a b =
      pair (S := S) derive decodeCoin decodeQuery ε parent response H' a b :=
  BackendFS.high_off (RuntimeVerifier.first binary P cfg).participant derive S.oracle decodeCoin decodeQuery ε S.oracle_off
    g.batchingIndex_next encode parent response H H' h a b

theorem application_charged (point : (RuntimeVerifier.Point (g := g) (F' := F') (Base := Base) (Key := Key))) (H : (RuntimeVerifier.Point (g := g) (F' := F') (Base := Base) (Key := Key)) → Digest × C) (answer : Digest × C)
    (h : 1 ≤ RuntimeAdaptiveCharges.single S laws readers point H answer) :
    1 ≤ single laws readers encode derive decodeCoin decodeQuery cutoff ε point H answer :=
  h.trans (le_add_of_nonneg_right (BackendOracle.single_nonneg (RuntimeVerifier.first binary P cfg).participant g.batchingIndex_next
    encode derive S.oracle decodeCoin decodeQuery cutoff ε point H answer))

theorem backend_charged (point : (RuntimeVerifier.Point (g := g) (F' := F') (Base := Base) (Key := Key))) (H : (RuntimeVerifier.Point (g := g) (F' := F') (Base := Base) (Key := Key)) → Digest × C) (answer : Digest × C)
    (h : 1 ≤ BackendOracle.single (RuntimeVerifier.first binary P cfg).participant g.batchingIndex_next encode derive S.oracle
      decodeCoin decodeQuery cutoff ε point H answer) :
    1 ≤ single laws readers encode derive decodeCoin decodeQuery cutoff ε point H answer :=
  h.trans (le_add_of_nonneg_left (RuntimeAdaptiveCharges.single_nonneg S laws readers point H answer))

section Counts
variable (listBound : ∀ (point : RuntimeVerifier.Point (g := g) (F' := F') (Base := Base) (Key := Key)) H,
  (S.lists point.context (S.oracle H point.context)).card ≤ L)
variable (coinDecoder : BalancedDecoder C (JointResponse.Coin (RuntimeVerifier.first binary P cfg).participant))
variable (queryDecoder : BalancedDecoder C (LigeroFamily.QuerySet n t))
variable (hcoinDecode : coinDecoder.decode = decodeCoin) (hqueryDecode : queryDecoder.decode = decodeQuery)

include listBound coinDecoder queryDecoder hcoinDecode hqueryDecode in
theorem single_sum (pc : ProfileParameters (RuntimeVerifier.first binary P cfg).participant.backend)
    (hε : 0 ≤ ε) (point : (RuntimeVerifier.Point (g := g) (F' := F') (Base := Base) (Key := Key))) (H : (RuntimeVerifier.Point (g := g) (F' := F') (Base := Base) (Key := Key)) → Digest × C) :
    (∑ answer, single laws readers encode derive decodeCoin decodeQuery cutoff ε point H answer) ≤
      Fintype.card (Digest × C)*budget (L := L) encode cutoff ε pc point := by
  have ha := RuntimeAdaptiveCharges.single_sum S laws readers listBound point H
  have hb := BackendOracle.single_sum (RuntimeVerifier.first binary P cfg).participant g.batchingIndex_next encode derive S.oracle
    decodeCoin decodeQuery cutoff ε coinDecoder.fiber queryDecoder.fiber
    (fun coin => by simpa only [hcoinDecode] using coinDecoder.fiber_bound coin)
    (fun query => by simpa only [hqueryDecode] using queryDecoder.fiber_bound query)
    coinDecoder.balanced.le queryDecoder.balanced.le pc hε point H
  simp only [single,sum_add_distrib]
  exact (add_le_add ha hb).trans_eq (by unfold budget RoleBudgets.openingBudget; ring)

include coinDecoder queryDecoder hcoinDecode hqueryDecode in
theorem pair_sum [Nonempty C] (pc : HahnSystemCertificate (RuntimeVerifier.first binary P cfg).participant.backend) (hθ : pc.threshold ≤ ε)
    (hactive : CodingTheory.UniformFamilyBound n pc.columnCutoff (k+2*s-1) pc.listBound)
    (hbound : pc.listBound ≤ Nat.card (RuntimeVerifier.first binary P cfg).participant.Carrier) (parent : (BackendQueries.Parent g.roles Key (RuntimeVerifier.Block (g := g) (F' := F') (Base := Base)) Digest g.batchingIndex)) (H : (RuntimeVerifier.Point (g := g) (F' := F') (Base := Base) (Key := Key)) → Digest × C) :
    (∑ response, ∑ a, ∑ b, pair (S := S) derive decodeCoin decodeQuery ε parent response H a b) ≤
      (Fintype.card (Digest × C) : ℚ)^2 * JointResponse.activeHighBudget (RuntimeVerifier.first binary P cfg).participant pc :=
  BackendFS.high_sum_active (RuntimeVerifier.first binary P cfg).participant derive S.oracle decodeCoin decodeQuery ε
    coinDecoder.fiber queryDecoder.fiber
    (fun coin => by simpa only [hcoinDecode] using coinDecoder.fiber_bound coin)
    (fun query => by simpa only [hqueryDecode] using queryDecoder.fiber_bound query)
    coinDecoder.balanced.le queryDecoder.balanced.le pc hθ hactive hbound parent H

end Counts

variable [Fintype Key] [Fintype Base] [Fintype F']

omit [Fintype C] in
theorem point_budget_le (hencode : Function.Injective encode)
    (pc : ProfileParameters (RuntimeVerifier.first binary P cfg).participant.backend)
    (highBudget total : ℚ)
    (happ : ∀ role, Standalone.ApplicationCharging.roundBudget B L role ≤ total)
    (hp : pc.rankError+highBudget ≤ total)
    (ho : RoleBudgets.openingBudget (s := s) (n := n) (t := t) cutoff ε ≤ total)
    (ht : 0 ≤ total) (point : (RuntimeVerifier.Point (g := g) (F' := F') (Base := Base) (Key := Key))) :
    budget (L := L) encode cutoff ε pc point +
      (∑ parent : (BackendQueries.Parent g.roles Key (RuntimeVerifier.Block (g := g) (F' := F') (Base := Base)) Digest g.batchingIndex), if parent.point = point then highBudget else 0) ≤ total := by
  unfold budget
  rw [show RuntimeAdaptiveCharges.budget (B := B) L point = Standalone.ApplicationCharging.budget
    (B := B) (L := L) point by cases point <;> rfl]
  exact RoleBudgets.point_budget_le (B := B) (L := L)
    (RuntimeVerifier.first binary P cfg).participant encode cutoff ε hencode pc highBudget total happ hp ho ht point

end LfzkV2.Standalone.Soundness.RuntimeCharges
