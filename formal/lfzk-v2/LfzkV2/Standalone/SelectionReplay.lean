import LfzkV2.Current.Prefix
import LfzkV2.Standalone.Selection

/-! The selected candidate at a later query (`Current.SelectionReplay` for one
field) is reconstructed from the first boundary's answer and the fingerprint
response already present in that query's prefix. Changing the query's own
answer cannot change the candidate list, the selection challenge, or the
selected cells. -/
noncomputable section
namespace LfzkV2.Standalone.Selection
open WitnessSelection LfzkV2.Current

variable {roles : List Role} {Key Block Link Body C Oracle B IB : Type}
variable [Field B] [DecidableEq B] [Fintype IB]

local notation "Point" => Input roles Key Block Link Body

def atPoint
    (lists : Key → Oracle → Finset (WitnessSelection.Candidate B IB))
    (decode : C → Coins B IB)
    (response : Point → B × B)
    (oracle : (Point → Link × C) → Key → Oracle)
    (point : Point) (H : Point → Link × C) : Option (Candidate B IB) :=
  if h : 0 < point.rank then
    (Context.mk (lists point.context (oracle H point.context))
      (decode (point.priorAnswers H ⟨0,h⟩)) (response point)).extract
  else none

/-- The cut-trace property is needed only at this point. The response
decoder reads the fixed query preimage and has no oracle argument. -/
theorem atPoint_off
    (lists : Key → Oracle → Finset (WitnessSelection.Candidate B IB))
    (decode : C → Coins B IB)
    (response : Point → B × B)
    (oracle : (Point → Link × C) → Key → Oracle)
    (hoff : ∀ point H H', Bcs.TotalOracle.AgreeOff point H H' →
      oracle H point.context = oracle H' point.context)
    (point : Point) (H H' : Point → Link × C)
    (h : Bcs.TotalOracle.AgreeOff point H H') :
    atPoint lists decode response oracle point H = atPoint lists decode response oracle point H' := by
  unfold atPoint
  rw [point.priorAnswers_off h, hoff point H H' h]

end LfzkV2.Standalone.Selection
