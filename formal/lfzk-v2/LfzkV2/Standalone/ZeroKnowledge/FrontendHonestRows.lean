import LfzkV2.Standalone.ZeroKnowledge.FrontendFullCoupling
import LfzkV2.Standalone.ZeroKnowledge.BackendStatement

/-! Honest completeness at the authenticated affine-statement boundary
(`Current.ZeroKnowledge.Frontend.HonestRows`, binary part, and
`FrontendHonestBinaryRows`, for one field). The ordinary circuit truth
hypothesis implies the actual compiler rows at the physical cell addresses:
the binary frontend's terminal rows and two packing rows are true on its
complete physical witness vector. Fingerprints use those same cells,
including all later pads and the two dedicated masks, which are absent from
the frontend equations. There are no virtual inputs. -/
noncomputable section
set_option maxRecDepth 4096
namespace LfzkV2.Standalone.ZeroKnowledge.Frontend.HonestRows
open LfzkV2.Current hiding LayerPayload
open LfzkV2.Current.ZeroKnowledge LfzkV2.Current.ZeroKnowledge.Frontend
open SumcheckV2 DualPacking.ArtinSchreier
open scoped Classical

variable {c : Standalone.CertifiedProfile} {B : Type} [Field B] [Fintype B] [DecidableEq B] [Algebra (ZMod 2) B]
variable (S : Runtime c B) {Key Base C : Type}

theorem binary_fingerprints
    (coefficients : WitnessSelection.Coins B S.binary.Original)
    (original : Fin S.binary.nPrivate → Bool) (tape : CompleteHonest.Tape S) (masks : B × B) :
    RowsHold (FingerprintRows.rows
      (fun i => CellLayout.selected S.binary.cells (.inl i))
      (fun i => CellLayout.selected S.binary.cells (.inr i)) coefficients
      (WitnessSelection.fingerprint coefficients (CompleteHonest.binaryCandidate S original tape masks)))
      (CompleteHonest.binaryCells S original tape ((finTwoArrowEquiv B).symm masks)) := by
  apply (FingerprintRows.rows_iff _ _ _ _ _).mpr
  rw [CompleteHonest.binaryCandidate_project]

/-- The verifier's input readback of the honest cells is the honest input
array. -/
theorem binary_inputs (original : Fin S.binary.nPrivate → Bool) (tape : CompleteHonest.Tape S)
    (selection : Fin 2 → B) :
    S.binary.packing.virtualInputs S.binary.inputIndex S.binary.setup.virtualIndex S.binary.packedIndex
      (Current.Adapter.Circuit.bitValue ∘ S.binary.publicBits) S.binary.setup.virtualInputs
      (CompleteHonest.binaryCells S original tape selection) = CompleteHonest.arrayOf S original := by
  unfold Packed.Statement.virtualInputs CompleteHonest.arrayOf
  congr 1
  funext i
  exact PackingCells.unpack_values (CompleteSimulation.degree_pos S) S.binary.capacity S.binary.basis original
    ((PackingCells.freeMaskEquiv (CompleteSimulation.degree_pos S)).symm tape.packing.1) tape.packing.2
    (CompleteHonest.binaryPads S tape.binary) selection i

variable (samples : CompleteSimulation.Samples B C)
variable (base : CompleteSimulation.BaseWriter S (Base := Base) (C := C))
variable (H : CompleteSimulation.Point S (Key := Key) (Base := Base) → Digest × C)

def binaryRows (selected : CompleteSimulation.State S (Key := Key) (Base := Base) (C := C))
    (payload : Layered.Replay.Payload S.binary.circuit)
    (U delta : Fin S.binary.degree → B) (A : B) : List (LinearRow S.binary.Slot B) :=
  let circuit := S.binary.circuit
  let read := CompleteSimulation.binaryReplay S samples base H selected payload
  let messages := messagesFromSetup circuit read.1 payload
  let constraints := (Linear.buildConstraints (circuit.proof messages 0)).getD ⟨[],zeroClaim⟩
  Layered.Packed.virtualRows S.binary.packing constraints (circuit.inputWeights messages 0)
    S.binary.inputIndex S.binary.setup.virtualIndex S.binary.packedIndex
    (CellLayout.Binary.pad S.binary.words S.binary.degree S.binary.pads)
    (Current.Adapter.Circuit.bitValue ∘ S.binary.publicBits) S.binary.setup.virtualInputs U delta A

theorem binary_rows
    (selected : CompleteSimulation.State S (Key := Key) (Base := Base) (C := C))
    (original : Fin S.binary.nPrivate → Bool) (tape : CompleteHonest.Tape S)
    (selection : Fin 2 → B) (delta : Fin S.binary.degree → B)
    (valid : S.binary.circuit.Satisfies (CompleteHonest.arrayOf S original)) :
    let payload := CompleteHonest.binaryMessageEquiv S samples base H selected
      (CompleteHonest.arrayOf S original) tape.binary
    let inst := CompleteHonest.packingInstance S samples base H selected payload original tape
    (∀ i, DualPacking.ArtinSchreier.traceF (ZMod 2) (inst.honestU i) = 0) ∧
      RowsHold (binaryRows S samples base H selected payload inst.honestU delta (inst.honestA delta))
        (CompleteHonest.binaryCells S original tape selection) := by
  dsimp only
  have holds := CompletePacking.binary_constraints S samples base H selected _ valid tape.binary
  unfold binaryRows
  let payload := CompleteHonest.binaryMessageEquiv S samples base H selected
    (CompleteHonest.arrayOf S original) tape.binary
  let circuit := S.binary.circuit
  let read := CompleteSimulation.binaryReplay S samples base H selected payload
  let messages := messagesFromSetup circuit read.1 payload
  let constraints := (Linear.buildConstraints (circuit.proof messages 0)).getD ⟨[],zeroClaim⟩
  have hpad : CompleteHonest.binaryCells S original tape selection ∘
      CellLayout.Binary.pad S.binary.words S.binary.degree S.binary.pads = CompleteHonest.binaryPads S tape.binary := by
    funext i
    exact PackingCells.pad_value _ _ _ _ _ _ i
  have hinput := binary_inputs S original tape selection
  have hholds : constraints.Holds (CompleteHonest.binaryCells S original tape selection ∘
      CellLayout.Binary.pad S.binary.words S.binary.degree S.binary.pads)
      (dot (circuit.inputWeights messages 0) (S.binary.packing.virtualInputs S.binary.inputIndex
        S.binary.setup.virtualIndex S.binary.packedIndex
        (Current.Adapter.Circuit.bitValue ∘ S.binary.publicBits) S.binary.setup.virtualInputs
        (CompleteHonest.binaryCells S original tape selection))) := by
    rw [hpad,hinput]
    exact holds
  have hmask : frobenius (ZMod 2) B
      (S.binary.packing.realize (CompleteHonest.binaryCells S original tape selection)).r =
      (S.binary.packing.realize (CompleteHonest.binaryCells S original tape selection)).b := by
    exact (congrArg (frobenius (ZMod 2) B) (PackingCells.random_value _ _ _ _ _ _)).trans
      (PackingCells.frobenius_value _ _ _ _ _ _).symm
  have complete := Layered.Packed.honest_virtual_rows S.binary.packing constraints
    (circuit.inputWeights messages 0) S.binary.inputIndex S.binary.setup.virtualIndex
    S.binary.packedIndex (Current.Adapter.Circuit.bitValue ∘ S.binary.publicBits) S.binary.setup.virtualInputs
    (CellLayout.Binary.pad S.binary.words S.binary.degree S.binary.pads)
    (CompleteHonest.binaryCells S original tape selection) hholds delta hmask
  have instance_eq :
      ((S.binary.packing.withVirtualSource S.binary.packedIndex constraints.inputClaim
        (CellLayout.Binary.pad S.binary.words S.binary.degree S.binary.pads)
        (circuit.inputWeights messages 0) S.binary.inputIndex S.binary.setup.virtualIndex
        (Current.Adapter.Circuit.bitValue ∘ S.binary.publicBits) S.binary.setup.virtualInputs).realize
          (CompleteHonest.binaryCells S original tape selection)) =
        CompleteHonest.packingInstance S samples base H selected payload original tape := by
    unfold CompleteHonest.packingInstance CompleteHonest.packingInstanceFromRead CompleteHonest.binaryCells
    erw [PackingCells.source_realize,PackingCells.source_realize]
    rfl
  exact Eq.mp (congrArg (fun inst =>
    (∀ i, DualPacking.ArtinSchreier.traceF (ZMod 2) (inst.honestU i) = 0) ∧
      RowsHold (Layered.Packed.virtualRows S.binary.packing constraints (circuit.inputWeights messages 0)
        S.binary.inputIndex S.binary.setup.virtualIndex S.binary.packedIndex
        (CellLayout.Binary.pad S.binary.words S.binary.degree S.binary.pads)
        (Current.Adapter.Circuit.bitValue ∘ S.binary.publicBits) S.binary.setup.virtualInputs
          inst.honestU delta (inst.honestA delta))
        (CompleteHonest.binaryCells S original tape selection)) instance_eq) complete

theorem binary_rows_selected
    (selected : CompleteSimulation.State S (Key := Key) (Base := Base) (C := C))
    (original : Fin S.binary.nPrivate → Bool) (tape : CompleteHonest.Tape S) (masks : B × B)
    (delta : Fin S.binary.degree → B) (coefficients : WitnessSelection.Coins B S.binary.Original)
    (valid : S.binary.circuit.Satisfies (CompleteHonest.arrayOf S original)) :
    let payload := CompleteHonest.binaryMessageEquiv S samples base H selected
      (CompleteHonest.arrayOf S original) tape.binary
    let inst := CompleteHonest.packingInstance S samples base H selected payload original tape
    RowsHold (binaryRows S samples base H selected payload inst.honestU delta (inst.honestA delta) ++
      FingerprintRows.rows
        (fun i => CellLayout.selected S.binary.cells (.inl i))
        (fun i => CellLayout.selected S.binary.cells (.inr i)) coefficients
        (WitnessSelection.fingerprint coefficients (CompleteHonest.binaryCandidate S original tape masks)))
      (CompleteHonest.binaryCells S original tape ((finTwoArrowEquiv B).symm masks)) := by
  have front := (binary_rows S samples base H selected original tape
    ((finTwoArrowEquiv B).symm masks) delta valid).2
  have selected := binary_fingerprints S coefficients original tape masks
  dsimp only
  intro row member
  rcases List.mem_append.mp member with member | member
  · exact front row member
  · exact selected row member

end LfzkV2.Standalone.ZeroKnowledge.Frontend.HonestRows
