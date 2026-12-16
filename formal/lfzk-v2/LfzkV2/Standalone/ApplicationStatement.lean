import LfzkV2.Current.ApplicationStatement
import LfzkV2.Standalone.Application

/-! The late affine statement of the standalone protocol
(`Current.ApplicationStatement` for one field). It consumes only frontend data
and the already-bound fingerprint messages; backend answers, opened rows and
authentication are absent from this input type. -/
noncomputable section
namespace LfzkV2.Standalone.Application
open RecursivePolygero SumcheckV2 WitnessSelection LfzkV2.Current
open LfzkV2.Current.Application (FieldBackend FieldBackend.participant)

variable {B I J SlotB PadB IB CB : Type}
variable [Field B] [Fintype B] [DecidableEq B] [Algebra (ZMod 2) B]
  [Fintype I] [DecidableEq I] [Fintype J] [Fintype IB] [DecidableEq IB]
variable {k s n t : ℕ}

/-- Exactly the data needed to construct the appended affine statement. -/
structure StatementData (A : System B I J SlotB PadB IB CB) (P : FieldBackend B k s n t) where
  primaryB : SlotB → Fin P.backend.nw × Fin P.backend.q
  coinsB : Coins B IB
  targetB : B × B
  equationsB : P.backend.Equations ≃ Fin
    (A.binary.rows ++ FingerprintRows.rows (fun i => A.binaryLayout (.inl i))
      (fun j => A.binaryLayout (.inr j)) coinsB targetB).length

namespace StatementData
variable {A : System B I J SlotB PadB IB CB} {P : FieldBackend B k s n t}

def statement (d : StatementData A P) : JointResponse.Statement P.participant :=
  FingerprintRows.statement P.backend A.binary.rows d.primaryB
    (fun i => A.binaryLayout (.inl i)) (fun j => A.binaryLayout (.inr j))
    d.coinsB d.targetB d.equationsB

/-- A prefix reader may reconstruct the challenge-dependent circuit together
with this data; the statement is one fixed function of that prefix. -/
def compile (d : Σ A : System B I J SlotB PadB IB CB, StatementData A P) :
    JointResponse.Statement P.participant :=
  d.2.statement

end StatementData
end LfzkV2.Standalone.Application
