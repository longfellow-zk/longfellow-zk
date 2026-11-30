import LfzkV2.Current.QueryPacket
import LfzkV2.Current.StrandQueryCodec
import LfzkV2.Current.StrandSearch
import TranscriptV2.StrandVerifierCoupling
import LfzkV2.Current.StrandRuntime
import LfzkV2.Standalone.Replay

/-! The one-field part of `Current.StrandRuntime`; the generic part is imported. -/
noncomputable section
namespace LfzkV2.Standalone.StrandRuntime
open LfzkV2.Current
open CanonicalPrefix QueryRuntime
open scoped Classical
open TranscriptV2
open LfzkV2.Current.StrandRuntime
section CompleteBody
variable {g : Standalone.Geometry} {F' : Type} {Authentication Key Fresh C : Type} {capacity : ℕ}
variable (wire : NodeWire) (bodyCodec : WholeCodec (Standalone.Body g F' Authentication))
variable (encoding : Replay.Encoding g F' Authentication Key (Block capacity Fresh) C)

/-- The existing complete-proof replay owns the body used by the strand
seal. A caller cannot replace it with a separately chosen final message. -/
theorem complete_body_node (initial : Digest) (proof : Replay.Output g F' Authentication)
    (H : Replay.Point g F' Authentication Key (Block capacity Fresh) → Digest × C) :
    ∃ state, (history wire bodyCodec ((encoding.chain initial).finalSealPoint proof H)).input.encode =
      TranscriptV2.StrandTranscript.sealNodeInput wire.sealFrame state (bodyCodec.encode proof.body) := by
  obtain ⟨past,equal⟩ := encoding.finalSealPoint_body initial proof H
  rw [equal]
  exact history_final_input wire bodyCodec past proof.body

end CompleteBody

end LfzkV2.Standalone.StrandRuntime
