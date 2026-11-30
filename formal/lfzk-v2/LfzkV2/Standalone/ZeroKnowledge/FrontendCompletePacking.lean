import LfzkV2.Current.ZeroKnowledge.FrontendCorrectness
import LfzkV2.Standalone.ZeroKnowledge.CompleteFrontend
import LfzkV2.Layered.PackedProver

/-! The binary sumcheck and the packing protocol share one physical pad
suffix (`Current.ZeroKnowledge.Frontend.CompletePacking` for one field).
The circuit is fixed and has no virtual inputs, so the final input equation
is exactly the source equation passed to the packing protocol. -/
noncomputable section
set_option maxRecDepth 2048
namespace LfzkV2.Standalone.ZeroKnowledge.Frontend.CompletePacking
open LfzkV2.Current hiding LayerPayload
open LfzkV2.Current.ZeroKnowledge LfzkV2.Current.ZeroKnowledge.Frontend
open SumcheckV2
open scoped Classical

variable {c : Standalone.CertifiedProfile} {B : Type} [Field B] [Fintype B] [DecidableEq B] [Algebra (ZMod 2) B]
variable (S : Runtime c B) {Key Base C : Type}

/-- The final input claim on the honest array is the substituted claim over
the public side and the committed bits. -/
theorem binaryInputs_dot (original : Fin S.binary.nPrivate → Bool) (weights : Cube S.binary.input → B) :
    dot weights (CompleteHonest.arrayOf S original) =
      dot (substitutedPublicWeights (fun i => weights (S.binary.inputIndex (.inl i)))
          (fun v => weights (S.binary.setup.virtualIndex v)))
        (substitutedPublicInputs (Current.Adapter.Circuit.bitValue ∘ S.binary.publicBits)
          S.binary.setup.virtualInputs) +
      dot (substitutedPrivateWeights (fun i => weights (S.binary.inputIndex (.inr i)))
          (fun v => weights (S.binary.setup.virtualIndex v)) S.binary.setup.virtualInputs)
        (fun i => if original i then 1 else 0) := by
  unfold CompleteHonest.arrayOf
  rw [virtual_input_sum]
  simp only [dot,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr]
  rfl

theorem binaryPads_assignment (tape : CircuitTape S.binary.circuit) :
    Assignment S.binary.circuit S.binary.padPlan tape (CompleteHonest.binaryPads S tape) := by
  apply assignment_of_values
  intro i
  rfl

variable (samples : CompleteSimulation.Samples B C)
variable (base : CompleteSimulation.BaseWriter S (Base := Base) (C := C))
variable (H : CompleteSimulation.Point S (Key := Key) (Base := Base) → Digest × C)

/-- The compiler's affine equations hold on the physical sumcheck pad
suffix, including the derived product cell at each layer. -/
theorem binary_constraints
    (selected : CompleteSimulation.State S (Key := Key) (Base := Base) (C := C))
    (inputs : Cube S.binary.input → B) (valid : S.binary.circuit.Satisfies inputs)
    (tape : CircuitTape S.binary.circuit) :
    let payload := CompleteHonest.binaryMessageEquiv S samples base H selected inputs tape
    let read := CompleteSimulation.binaryReplay S samples base H selected payload
    let circuit := S.binary.circuit
    let messages := messagesFromSetup circuit read.1 payload
    let constraints := (Linear.buildConstraints (circuit.proof messages 0)).getD ⟨[],zeroClaim⟩
    constraints.Holds (CompleteHonest.binaryPads S tape) (dot (circuit.inputWeights messages 0) inputs) := by
  dsimp only
  have h := realCircuit_constraints
    (CompleteTranscript.reader (Equiv.refl B) samples.binary samples.binaryNonzero base H)
    S.plan S.binary.padPlan inputs valid selected tape
    (CompleteHonest.binaryPads S tape) (binaryPads_assignment S tape)
  obtain ⟨constraints,built,holds⟩ := h
  exact Eq.mpr (congrArg (fun cs : Option (Linear.Constraints (Fin S.binary.pads) B) =>
    (cs.getD ⟨[],zeroClaim⟩).Holds (CompleteHonest.binaryPads S tape) _) built) holds

/-- A true binary circuit on the honest array supplies the packer's
substituted source equality. -/
theorem packingInstance_valid
    (selected : CompleteSimulation.State S (Key := Key) (Base := Base) (C := C))
    (original : Fin S.binary.nPrivate → Bool) (tape : CompleteHonest.Tape S)
    (valid : S.binary.circuit.Satisfies (CompleteHonest.arrayOf S original)) :
    let payload := CompleteHonest.binaryMessageEquiv S samples base H selected
      (CompleteHonest.arrayOf S original) tape.binary
    let inst := CompleteHonest.packingInstance S samples base H selected payload original tape
    inst.target = inst.trueValue := by
  dsimp only
  have h := binary_constraints S samples base H selected _ valid tape.binary
  have inputEquation := h.2.trans (binaryInputs_dot S original _)
  dsimp only [CompleteHonest.packingInstance,CompleteHonest.packingInstanceFromRead,CompleteHonest.binaryCells]
  apply PackingCells.source_valid
  exact inputEquation

/-- The honest packing instance varies only through its dedicated free
masks and r. The Frobenius cell is derived from that same r. -/
theorem packingInstance_change_coins
    (selected : CompleteSimulation.State S (Key := Key) (Base := Base) (C := C))
    (payload : Layered.Replay.Payload S.binary.circuit)
    (original : Fin S.binary.nPrivate → Bool) (tape : CompleteHonest.Tape S)
    (coins : Packing.Tape (F := B) (CompleteSimulation.pivot S)) :
    CompleteHonest.packingInstance S samples base H selected payload original { tape with packing := coins } =
    Packing.honest (CompleteHonest.packingInstance S samples base H selected payload original tape) coins := by
  unfold CompleteHonest.packingInstance CompleteHonest.packingInstanceFromRead
  dsimp only [CompleteHonest.binaryCells]
  have masks : PackingCells.freeMask (CompleteSimulation.degree_pos S)
      ((PackingCells.freeMaskEquiv (CompleteSimulation.degree_pos S)).symm coins.1) = coins.1 :=
    (PackingCells.freeMaskEquiv (CompleteSimulation.degree_pos S)).apply_symm_apply coins.1
  refine (PackingCells.source_change_masks S.binary.degree_gt S.binary.capacity
    S.binary.basis _ _ _ _ original
    ((PackingCells.freeMaskEquiv (CompleteSimulation.degree_pos S)).symm tape.packing.1) tape.packing.2
    (CompleteHonest.binaryPads S tape.binary) (0 : Fin 2 → B)
    ((PackingCells.freeMaskEquiv (CompleteSimulation.degree_pos S)).symm coins.1) coins.2 (0 : Fin 2 → B)).trans ?_
  exact congrArg (Packing.honest _) (Prod.ext masks rfl)

end LfzkV2.Standalone.ZeroKnowledge.Frontend.CompletePacking
