import LfzkV2.Current.Application
import LfzkV2.Standalone.BackendSelection

/-! The application boundary of the standalone protocol (`Current.Application`
for one field). The selected candidate fixes all private cells, including the
pads; the backend authenticates the packed frontend's compiled rows. This
module reduces those rows to circuit truth or the explicit algebraic events,
and locates circuit events at transcript boundaries. There is no prime
frontend, adapter, rescaling or conversion event. -/
noncomputable section
namespace LfzkV2.Standalone.Application
open SumcheckV2 DualPacking.ArtinSchreier WitnessSelection LfzkV2.Current
open LfzkV2.Current.Application (Replay)

variable {B I J SlotB PadB IB CB : Type}
variable [Field B] [Fintype B] [DecidableEq B] [Algebra (ZMod 2) B]
  [Fintype I] [DecidableEq I] [Fintype J] [Fintype IB] [DecidableEq IB]

/-- Public layout, parsed messages and the actual frontend challenges. -/
structure System (B I J SlotB PadB IB CB : Type)
    [Field B] [Fintype B] [DecidableEq B] [Algebra (ZMod 2) B]
    [Fintype I] [DecidableEq I] [Fintype J] [Fintype IB] [DecidableEq IB] where
  binary : Frontend.Packed B I J SlotB PadB
  binaryReplay : Replay binary.circuit binary.messages CB
  binaryLayout : (IB ⊕ Fin 2) ≃ SlotB
  trace : ∀ k, traceF (ZMod 2) (binary.U k) = 0

namespace System
variable (A : System B I J SlotB PadB IB CB)

abbrev Witness (_A : System B I J SlotB PadB IB CB) := Candidate B IB

def binaryRead (w : A.Witness) : SlotB → B := FingerprintRows.realize A.binaryLayout w

def True (w : A.Witness) : Prop :=
  A.binary.circuit.Satisfies (A.binary.inputs (A.binaryRead w))

/-- Each alternative is a concrete local algebraic event. Circuit failures
carry the transcript query index; the packing event keeps its own block. -/
def Bad (w : A.Witness) : Prop :=
  (∃ query < FrontendReplay.slots A.binary.circuit,
    A.binaryReplay.BadAt (A.binary.inputs (A.binaryRead w))
      (A.binaryRead w ∘ A.binary.coordinate) query) ∨
  A.binary.source.Bad (A.binaryRead w) A.binary.U A.binary.delta

/-- Authentication of the actual compiled rows suffices for the complete
algebraic application reduction. -/
theorem rows_reduction (w : A.Witness)
    (hbinary : RowsHold A.binary.rows (A.binaryRead w)) : A.True w ∨ A.Bad w := by
  rcases A.binary.rows_satisfy_or_bad (A.binaryRead w) A.trace hbinary with htrue | hc | hp
  · exact Or.inl htrue
  · exact Or.inr (Or.inl (A.binaryReplay.bad_cover _ _ hc))
  · exact Or.inr (Or.inr hp)

end System
end LfzkV2.Standalone.Application
