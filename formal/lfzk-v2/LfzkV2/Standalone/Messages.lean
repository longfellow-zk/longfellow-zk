import LfzkV2.Standalone.Schedule
import LfzkV2.Current.Messages

/-! Message and ideal challenge shapes for the standalone schedule, over the
one field `F`. They mirror `Current.Messages` without the prime side: one
fingerprint pair, one frontend payload, one backend body, and no adapter
advice or split mask. As there, uniformity of the samples is an ideal-XOF
correspondence obligation. -/
namespace LfzkV2.Standalone
open LfzkV2.Current

abbrev Candidate (g : Geometry) (F : Type) :=
  WitnessSelection.Candidate F (Fin g.binaryCells)

abbrev FingerprintCoins (g : Geometry) (F : Type) :=
  WitnessSelection.Coins F (Fin g.binaryCells)

structure BatchSamples (g : Geometry) (F : Type) where
  affine : Fin g.affineRows → F
  polynomials : Fin g.batchedRows → Fin (g.maskingDegree + 1) → F

/-- Ordered columns sampled without replacement. -/
abbrev OpeningSamples (g : Geometry) := Fin g.openings ↪ Fin g.columns

/-- Samples read at each boundary. Prime-side and adapter roles never occur
in the standalone schedule (`Geometry.no_prime`); they read nothing. -/
abbrev Samples (g : Geometry) (F : Type) [Zero F] : Role → Type
  | .fingerprint => FingerprintCoins g F
  | .inputAssertions .binary entries => Fin ((entries.map (·.outputs)).sum) → F
  | .assertions .binary _ entries fragments => WeightSamples F entries fragments
  | .sumcheck .binary .. => F
  | .terminal .binary .. => {x : F // x ≠ 0}
  | .combine .binary _ entries fragments _ => F × WeightSamples F entries fragments
  | .packing => Fin g.packingDegree → F
  | .batching => BatchSamples g F
  | .opening => OpeningSamples g
  | _ => Unit

structure Response (g : Geometry) (F : Type) where
  h : Fin (g.rowDimension + g.maskingDegree) → F
  z : Fin (2 * g.rowDimension) → F

structure FieldBody (g : Geometry) (F : Type) where
  response : Response g F
  rows : Fin (g.dataRows + 3) → Fin g.openings → F

/-- The complete logical proof body (`ZkProof`), including terminal
authentication. Statement identifiers are derived locally, so are absent; the
final seal is separate. -/
structure Body (g : Geometry) (F Authentication : Type) where
  commitment : Digest
  fingerprints : F × F
  binary : FrontendPayload F g.binary
  packing : PackingPayload F g.packingDegree
  binaryBackend : FieldBody g F
  authentication : Authentication

structure Proof (g : Geometry) (F Authentication : Type) where
  body : Body g F Authentication
  finalSeal : Digest

/-- The fresh payload absorbed inside a boundary, in addition to the earlier
bind-only actions, role metadata and counter. -/
abbrev RoundPayload (g : Geometry) (F : Type) : Role → Type
  | .sumcheck .binary .. => F × F
  | .terminal .binary .. => F
  | .combine .binary .. => F × F
  | .packing => Fin g.packingDegree → F
  | .batching => Digest
  | .opening => Response g F
  | _ => Unit

end LfzkV2.Standalone
