import LfzkV2.Current.ApplicationSetup
import LfzkV2.Standalone.Application

/-! Construct the standalone application's frontend system from public
circuit data and parsed messages (`Current.ApplicationSetup` for one field).
The circuit is the trusted application relation itself: there is no adapter
fragment, no shared or masked bits, and no per-proof virtual input
(`VirtualInputs::none()`). The binary layout, packing and pad plan are those
of the mdoc host participant (`CellLayout.Binary`). -/
noncomputable section
namespace LfzkV2.Standalone.ApplicationSetup
open SumcheckV2 WitnessSelection LfzkV2.Current
open scoped Classical

variable {B C : Type} [Field B] [Fintype B] [DecidableEq B] [Algebra (ZMod 2) B]

/-- Public input layout, packing basis and the trusted circuit. The input
array is `[public | committed private]`; all public inputs are Boolean. -/
structure BinaryPublic (B : Type) [Field B] [Algebra (ZMod 2) B] where
  input : ℕ
  nPublic : ℕ
  nPrivate : ℕ
  words : ℕ
  degree : ℕ
  out : ℕ
  degree_gt : 1 < degree
  basis : Module.Basis (Fin degree) (ZMod 2) B
  capacity : nPrivate ≤ words*degree
  inputIndex : (Fin nPublic ⊕ Fin nPrivate) ↪ Cube input
  publicBits : Fin nPublic → Bool
  circuit : Layered.Circuit B out input

namespace BinaryPublic
variable (s : BinaryPublic B)

def pads : ℕ := CellLayout.Pads.count s.circuit
def cells : ℕ := CellLayout.Binary.cells s.words s.degree s.pads
abbrev Slot := Fin (s.cells+2)
abbrev Original := Fin s.cells
abbrev Pad := Fin s.pads

/-- The fixed pad plan of the fixed circuit. -/
def padPlan : Layered.Replay.PadPlan (Pad := s.Pad) s.circuit :=
  CellLayout.Pads.plan _ id

def packing : Packed.Statement (ZMod 2) B (Fin s.degree) (Fin s.words) s.Slot :=
  CellLayout.Binary.packing s.degree_gt s.basis 0 ⟨0,[]⟩

def packedIndex : Fin s.nPrivate ↪ (Fin s.words × Fin s.degree) :=
  CellLayout.primary (by have := s.degree_gt; omega) s.capacity

def publicInputs : Fin s.nPublic → B := Adapter.Circuit.bitValue ∘ s.publicBits

/-- The circuit, its pad plan and its input layout are fixed; there are no
virtual inputs. -/
def setup : FrontendVerifier.PackedSetup B (Fin s.degree) (Fin s.words) s.Slot s.Pad where
  out := s.out
  input := s.input
  nPublic := s.nPublic
  nPrivate := s.nPrivate
  circuit := s.circuit
  packing := s.packing
  inputIndex := s.inputIndex
  packedIndex := s.packedIndex
  publicInputs := s.publicInputs
  nVirtual := 0
  virtualIndex := Function.Embedding.ofIsEmpty
  virtualInputs := Fin.elim0
  coordinate := CellLayout.Binary.pad s.words s.degree s.pads
  plan := s.padPlan

/-- Committed inputs: the public prefix and the decoded private cells. -/
def committed (values : s.Slot → B) : Cube s.input → B :=
  s.packing.inputs s.inputIndex s.packedIndex s.publicInputs values

omit [Fintype B] [DecidableEq B] in
theorem committed_bit (values : s.Slot → B) (i : Cube s.input) :
    s.committed values i = 0 ∨ s.committed values i = 1 := by
  by_cases h : ∃ j, s.inputIndex j = i
  · obtain ⟨j,rfl⟩ := h
    cases j with
    | inl j =>
        simp only [committed, publicInputs, Packed.Statement.inputs, circuitInputs, zeroExtend_apply,
          Sum.elim_inl, Function.comp_apply]
        cases s.publicBits j <;> simp [Adapter.Circuit.bitValue]
    | inr j =>
        simp only [committed, Packed.Statement.inputs, circuitInputs, zeroExtend_apply, Sum.elim_inr,
          Function.comp_id]
        exact s.packing.unpack_binary_bit s.packedIndex values j
  · have hz : s.committed values i = 0 := by
      unfold committed Packed.Statement.inputs circuitInputs
      apply zeroExtend_outside
      simpa only [not_exists] using h
    exact Or.inl hz

def bits (candidate : Candidate B s.Original) : Cube s.input → Bool :=
  fun i => decide (s.committed (FingerprintRows.realize (CellLayout.selected s.cells) candidate) i = 1)

omit [Fintype B] in
theorem committed_eq_bits (candidate : Candidate B s.Original) :
    s.committed (FingerprintRows.realize (CellLayout.selected s.cells) candidate) =
      Adapter.Circuit.bitValue ∘ s.bits candidate := by
  funext i
  have hi := s.committed_bit (FingerprintRows.realize (CellLayout.selected s.cells) candidate) i
  rcases hi with hi | hi <;> simp [bits, Adapter.Circuit.bitValue, hi]

/-- The committed private bits of a selected candidate. -/
def privateBits (candidate : Candidate B s.Original) : Fin s.nPrivate → Bool :=
  fun i => s.bits candidate (s.inputIndex (.inr i))

end BinaryPublic

/-- Parsed messages and their boundary answers. -/
structure BinaryData (s : BinaryPublic B) (C : Type) where
  payload : Layered.Replay.Payload s.circuit
  decode : C → ℕ → B
  nonzero : C → Linear.TerminalSampling.Nonzero B
  answers : ℕ → C
  U : Fin s.degree → B
  delta : Fin s.degree → B
  A : B

namespace BinaryData
variable {s : BinaryPublic B} (d : BinaryData s C)
def frontend := s.setup.prepare d.payload d.decode d.nonzero d.answers d.U d.delta d.A
def replay := s.setup.replay d.payload d.decode d.nonzero d.answers d.U d.delta d.A
end BinaryData

/-- The trace is checked; packing, compilation, replay and the cell layout
are derived. -/
def decode (s : BinaryPublic B) (data : BinaryData s C) :
    Option (Application.System B (Fin s.degree) (Fin s.words) s.Slot s.Pad s.Original C) :=
  if ht : ∀ k, DualPacking.ArtinSchreier.traceF (ZMod 2) (data.U k) = 0 then
    some {
      binary := data.frontend
      binaryReplay := data.replay
      binaryLayout := CellLayout.selected s.cells
      trace := ht }
  else none

end LfzkV2.Standalone.ApplicationSetup
