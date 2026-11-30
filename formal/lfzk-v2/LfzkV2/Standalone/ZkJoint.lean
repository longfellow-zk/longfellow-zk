import LfzkV2.Current.ZkJoint
import LfzkV2.Standalone.ApplicationOracle
import LfzkV2.Standalone.SelectionPath

/-! The selected boundary of the standalone proof (`Current.ZkJoint` for one
field). The application supplies its public cell layout and compiled frontend
data; this boundary owns early selection and the mandatory appended
fingerprint equations. The per-field `SelectedField` is reused. -/
noncomputable section
namespace LfzkV2.Standalone.ZkJoint
open RecursivePolygero NonrecursiveFS Counting WitnessSelection LfzkV2.Current
open Standalone.ApplicationOracle
open Current.ZkJoint (SelectedField)
open Current.Application (FieldBackend FieldBackend.participant)

variable {k s n t : ℕ} {IB Key : Type}

namespace SelectedField
variable [Fintype IB]
variable {roles : List Role} {Block Link Body C : Type}
variable {P : Joint.Participant k s n t} (param : SelectedField P IB Key)

/-- The coefficients are read from one answer and the responses from the
already-bound rank-one prefix. The same cut oracle is later authenticated by
Polygero. -/
def source
    (coins : C → Coins P.Carrier IB)
    (responses : Input roles Key Block Link Body → P.Carrier × P.Carrier)
    (fallback : P.Carrier × P.Carrier)
    (cutOracle : (Input roles Key Block Link Body → Link × C) → Key → JointResponse.Oracle P)
    (cutOff : ∀ point H H', Bcs.TotalOracle.AgreeOff point H H' →
      cutOracle H point.context = cutOracle H' point.context) :
    SelectionSource roles Key Block Link Body C (JointResponse.Oracle P) P.Carrier IB where
  lists key W := (committedCandidates P.backend W param.cutoff).image (param.view key)
  coins := coins
  responses := Selection.responsesAt responses fallback
  oracle := cutOracle
  oracle_off := cutOff

end SelectedField

variable {B I J SlotB PadB CB : Type}
variable [Field B] [Fintype B] [DecidableEq B] [Algebra (ZMod 2) B]
  [Fintype I] [DecidableEq I] [Fintype J] [Fintype IB] [DecidableEq IB]
variable {A : Application.System B I J SlotB PadB IB CB} {P : FieldBackend B k s n t}

/-- Final authentication consumes the stored selection data together with
the frontend rows; its statement always appends both fingerprint equations. -/
def authenticate (data : Application.StatementData A P)
    (oracle : JointResponse.Oracle P.participant)
    (coin : JointResponse.Coin P.participant)
    (response : JointResponse.Response P.participant) (cutoff : ℕ) :
    Application.Authentication A P where
  prefixData := data
  oracle := oracle
  coin := coin
  response := response
  cutoff := cutoff

end LfzkV2.Standalone.ZkJoint
