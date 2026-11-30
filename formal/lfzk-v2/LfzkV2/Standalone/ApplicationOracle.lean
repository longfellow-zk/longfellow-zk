import LfzkV2.Current.ApplicationOracle
import LfzkV2.Standalone.ApplicationCover
import LfzkV2.Standalone.SelectionReplay

/-! Query-local tests for the non-layered parts of the standalone application
(`Current.ApplicationOracle` for one field). Data readers receive only the
fixed preimage and its strict ancestors. The tests are the actual fingerprint
and packing predicates; the packing data and the option-valued count are
reused from `Current.ApplicationOracle`. -/
noncomputable section
namespace LfzkV2.Standalone.ApplicationOracle
open Finset WitnessSelection SumcheckV2 LfzkV2.Current
open scoped Classical

variable {roles : List Role} {Key Block Link Body C Oracle B IB : Type}
variable [Field B] [Fintype B] [DecidableEq B] [Fintype IB]

local notation "Point" => Input roles Key Block Link Body

/-- The concrete early-selection replay interface. On an accepted path the
response reader is instantiated by the already-bound fingerprint response. -/
structure SelectionSource (roles : List Role) (Key Block Link Body C Oracle B IB : Type)
    [Field B] [DecidableEq B] [Fintype IB] where
  lists : Key → Oracle → Finset (WitnessSelection.Candidate B IB)
  coins : C → Coins B IB
  responses : Input roles Key Block Link Body → B × B
  oracle : (Input roles Key Block Link Body → Link × C) → Key → Oracle
  oracle_off : ∀ point H H', Bcs.TotalOracle.AgreeOff point H H' →
    oracle H point.context = oracle H' point.context

namespace SelectionSource
variable (S : SelectionSource roles Key Block Link Body C Oracle B IB)

def selected (point : Point) (H : Point → Link × C) : Option (Candidate B IB) :=
  Selection.atPoint S.lists S.coins S.responses S.oracle point H

omit [Fintype B] in
theorem selected_off (point : Point) (H H' : Point → Link × C)
    (h : Bcs.TotalOracle.AgreeOff point H H') : S.selected point H = S.selected point H' :=
  Selection.atPoint_off S.lists S.coins S.responses S.oracle S.oracle_off point H H' h

/-- This wrapper fixes the selected candidate and strict-prefix data before
testing an explicit current answer. -/
def test {D : Type} (read : (point : Point) → (Fin point.rank → C) → D)
    (bad : D → Candidate B IB → C → Prop) (point : Point) (H : Point → Link × C)
    (answer : C) : Prop :=
  ∃ w, S.selected point H = some w ∧ bad (read point (point.priorAnswers H)) w answer

omit [Fintype B] in
theorem test_off {D : Type} (read : (point : Point) → (Fin point.rank → C) → D)
    (bad : D → Candidate B IB → C → Prop) (point : Point) (H H' : Point → Link × C)
    (h : Bcs.TotalOracle.AgreeOff point H H') (answer : C) :
    S.test read bad point H answer ↔ S.test read bad point H' answer := by
  unfold test
  rw [S.selected_off point H H' h, point.priorAnswers_off h]

def selection (point : Point) (H : Point → Link × C) (answer : C) : Prop :=
  S.coins answer ∈ badCoins (S.lists point.context (S.oracle H point.context))

theorem selection_off (point : Point) (H H' : Point → Link × C)
    (h : Bcs.TotalOracle.AgreeOff point H H') (answer : C) :
    S.selection point H answer ↔ S.selection point H' answer := by
  unfold selection
  rw [S.oracle_off point H H' h]

theorem selection_card_mul_le [Fintype C] [Fintype (Coins B IB)]
    (decoder : BalancedDecoder C (Coins B IB))
    (hagrees : ∀ c, decoder.decode c = S.coins c)
    (point : Point) (H : Point → Link × C) :
    (univ.filter (S.selection point H)).card * Fintype.card B^2 ≤
      (S.lists point.context (S.oracle H point.context)).card.choose 2 * Fintype.card C := by
  let candidates := S.lists point.context (S.oracle H point.context)
  have hcard : Fintype.card (Coins B IB) = Fintype.card B^Fintype.card IB *
      Fintype.card B^Fintype.card IB := by
    simpa only [Fintype.card_prod, Fintype.card_fin, Fintype.card_fun] using
      Fintype.card_congr (show Coins B IB ≃
        Fin (Fintype.card (IB → B)) × Fin (Fintype.card (IB → B)) from
        Equiv.prodCongr (Fintype.equivFin (IB → B)) (Fintype.equivFin (IB → B)))
  have hlocal : (univ.filter fun a => a ∈ badCoins candidates).card * Fintype.card B^2 ≤
      candidates.card.choose 2 * Fintype.card (Coins B IB) := by
    simpa [hcard] using list_collision_card_mul_le candidates
  have h := decoder.bad_card_mul_le (fun a => a ∈ badCoins candidates)
    (candidates.card.choose 2) (Fintype.card B^2) (by
      convert! hlocal using 1
      congr 2
      ext a
      simp)
  convert h using 1
  congr 2
  ext c
  simp only [mem_filter]
  rw [hagrees]
  rfl

omit [Fintype B] in
theorem test_card_mul_le [Fintype C] {D : Type}
    (read : (point : Point) → (Fin point.rank → C) → D)
    (bad : D → Candidate B IB → C → Prop) (point : Point) (H : Point → Link × C)
    (numerator denominator : ℕ)
    (hlocal : ∀ d w, (univ.filter (bad d w)).card * denominator ≤
      numerator * Fintype.card C) :
    (univ.filter (S.test read bad point H)).card * denominator ≤
      numerator * Fintype.card C := by
  simpa only [test] using Current.ApplicationOracle.selected_card_mul_le (S.selected point H)
    (bad (read point (point.priorAnswers H))) numerator denominator
    (hlocal (read point (point.priorAnswers H)))

end SelectionSource
end LfzkV2.Standalone.ApplicationOracle
