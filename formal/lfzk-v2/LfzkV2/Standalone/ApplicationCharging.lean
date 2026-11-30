import LfzkV2.Current.ApplicationCharging
import LfzkV2.Standalone.ApplicationOracle
import LfzkV2.Standalone.SelectedFrontendOracle

/-! Local count-to-charge bounds and application role budgets of the
standalone schedule (`Current.ApplicationCharging` for one field). The
counting lemmas and `FrontendData` are reused; backend and final-seal
positions have zero application budget. -/
noncomputable section
namespace LfzkV2.Standalone.ApplicationCharging
open LfzkV2.Current LfzkV2.Current.ApplicationCharging
open Standalone.ApplicationOracle RecursivePolygero Counting SumcheckV2 Finset
open scoped Classical

variable {roles : List Role} {Key Block Link Body C Oracle B IB : Type}
variable [Field B] [Fintype B] [DecidableEq B] [Fintype IB] [Fintype C]
local notation "Point" => Input roles Key Block Link Body

/-- The frontend event of `d` at `point`, for the early-selected candidate. -/
def frontendBad {F Pad : Type} [Field F]
    (d : FrontendData F Pad (WitnessSelection.Candidate B IB) Point C)
    (S : SelectionSource roles Key Block Link Body C Oracle B IB)
    (point : Point) (H : Point → Link × C) (answer : C) : Prop :=
  d.start ≤ point.rank ∧ SelectedFrontendOracle.bad S.lists S.coins S.responses S.oracle
    d.circuit d.plan d.payload d.inputs d.pads d.decode d.nonzero d.start d.fallback point H answer

/-- Per-query budgets. Every frontend answer is within `2/(|F|-1)`: rounds
have degree two, and an opening or combine answer (alpha with the next
weights) is one affine cancellation. Selection is charged at its collision
count for a list of `L` candidates, packing at `1/|F|`. -/
def roundBudget (B : Type) [Fintype B] (L : ℕ) : Role → ℚ
  | .fingerprint => (L.choose 2 : ℚ)/(Fintype.card B : ℚ)^2
  | .inputAssertions .binary .. | .assertions .binary .. | .sumcheck .binary .. |
      .terminal .binary .. | .combine .binary .. => 2/((Fintype.card B-1 : ℕ) : ℚ)
  | .packing => 1/(Fintype.card B : ℚ)
  | _ => 0

variable {L : ℕ}

def budget (point : Point) : ℚ :=
  match point with
  | .round i .. => roundBudget B L (roles.get i)
  | .finalSeal .. => 0

end LfzkV2.Standalone.ApplicationCharging
