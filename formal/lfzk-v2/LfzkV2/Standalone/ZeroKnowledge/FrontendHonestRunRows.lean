import LfzkV2.Standalone.ZeroKnowledge.FrontendHonestRows

/-! Row truth for the actual honest frontend result
(`Current.ZeroKnowledge.Frontend.HonestStatement` and `HonestRunRows` for one
field). The helpers below reconstruct the staged compiler inputs from its
public messages, so the canonical parser bridge can consume these rows
without a satisfaction certificate or a second computation of the honest
circuit. Every cell, including the dedicated fingerprint masks, is read from
the actual physical layout. -/
noncomputable section
set_option maxRecDepth 4096
namespace LfzkV2.Standalone.ZeroKnowledge.Frontend.HonestRunRows
open LfzkV2.Current hiding LayerPayload
open LfzkV2.Current.ZeroKnowledge LfzkV2.Current.ZeroKnowledge.Frontend
open SumcheckV2
open scoped Classical

variable {c : Standalone.CertifiedProfile} {B : Type} [Field B] [Fintype B] [DecidableEq B] [Algebra (ZMod 2) B]
variable (S : Runtime c B) {Key Base C : Type}
variable (samples : CompleteSimulation.Samples B C)
variable (base : CompleteSimulation.BaseWriter S (Base := Base) (C := C))
variable (H : CompleteSimulation.Point S (Key := Key) (Base := Base) → Digest × C)

def binaryRows (firstState : CompleteSimulation.State S (Key := Key) (Base := Base) (C := C))
    (coefficients : WitnessSelection.Coins B S.binary.Original)
    (raw : CompleteSimulation.RawResult S Key Base C) :=
  HonestRows.binaryRows S samples base H
    (CompleteTranscript.bind firstState fun writes => { writes with fingerprints := some raw.fingerprints })
    raw.binaryPayload raw.packing.1 raw.delta raw.packing.2 ++
      FingerprintRows.rows
        (fun i => CellLayout.selected S.binary.cells (.inl i))
        (fun i => CellLayout.selected S.binary.cells (.inr i)) coefficients raw.fingerprints

theorem selected_rows
    (firstState : CompleteSimulation.State S (Key := Key) (Base := Base) (C := C))
    (coefficients : WitnessSelection.Coins B S.binary.Original)
    (original : Fin S.binary.nPrivate → Bool) (tape : CompleteHonest.Tape S) (masks : CompleteHonest.Masks (B := B))
    (valid : S.binary.circuit.Satisfies (CompleteHonest.arrayOf S original)) :
    let responses := CompleteHonest.responses S coefficients original tape masks
    let raw := CompleteHonest.runSelected S samples base H firstState responses original tape
    (∀ i, DualPacking.ArtinSchreier.traceF (ZMod 2) (raw.packing.1 i) = 0) ∧
      RowsHold (binaryRows S samples base H firstState coefficients raw)
        (CompleteHonest.binaryCells S original tape ((finTwoArrowEquiv B).symm masks)) := by
  let responses := CompleteHonest.responses S coefficients original tape masks
  let raw := CompleteHonest.runSelected S samples base H firstState responses original tape
  let selected := CompleteTranscript.bind firstState fun writes => { writes with fingerprints := some responses }
  have trace := (HonestRows.binary_rows S samples base H selected original tape
    ((finTwoArrowEquiv B).symm masks) raw.delta valid).1
  have staged := HonestRows.binary_rows_selected S samples base H selected original tape masks raw.delta
    coefficients valid
  exact ⟨trace,staged⟩

theorem run_rows
    (coefficients : C → WitnessSelection.Coins B S.binary.Original)
    (context : Key) (original : Fin S.binary.nPrivate → Bool)
    (tape : CompleteHonest.Tape S) (masks : CompleteHonest.Masks (B := B))
    (valid : S.binary.circuit.Satisfies (CompleteHonest.arrayOf S original)) :
    let first := CompleteTranscript.step base H (CompleteTranscript.initial context samples.fallback)
    let raw := CompleteHonest.run S samples base H coefficients context original tape masks
    (∀ i, DualPacking.ArtinSchreier.traceF (ZMod 2) (raw.packing.1 i) = 0) ∧
      RowsHold (binaryRows S samples base H first.2 (coefficients first.1) raw)
        (CompleteHonest.binaryCells S original tape ((finTwoArrowEquiv B).symm masks)) := by
  let first := CompleteTranscript.step base H (CompleteTranscript.initial context samples.fallback)
  exact selected_rows S samples base H first.2 (coefficients first.1) original tape masks valid

end LfzkV2.Standalone.ZeroKnowledge.Frontend.HonestRunRows
