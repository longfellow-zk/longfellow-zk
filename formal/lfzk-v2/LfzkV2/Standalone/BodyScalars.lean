import LfzkV2.Current.ByteCodecs
import LfzkV2.Standalone.Messages

/-! The scalar representation the standalone format writes
(`Current.BodyScalars` for one field): the GF(2^128) element codec. The proof
body, the transcript and the Merkle leaves all use it. There is no advice. -/
namespace LfzkV2.Standalone.ProofBodyCodec
open TranscriptV2.Framing (FieldCodec)

/-- Raw scalar representation. Scalar bytes carry no transcript-operation
tags inside the proof body. -/
structure Representations (F : Type) where
  binary : FieldCodec F
  binaryWidth : binary.width = 16

end LfzkV2.Standalone.ProofBodyCodec
