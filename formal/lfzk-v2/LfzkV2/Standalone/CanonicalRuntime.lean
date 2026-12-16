import LfzkV2.Standalone.Format
import LfzkV2.Standalone.RequestedApplication
import LfzkV2.Standalone.RuntimeAdaptiveStatement

/-! The standalone runtime verifier with canonical request packets
(`Current.CanonicalRuntime` for one field). Public bits are read back from
the first node, and the mandatory backend opening encoder reproduces those
same bytes. Field representations and trusted circuit topology are public
setup, not per-proof correspondence records. -/
noncomputable section
namespace LfzkV2.Standalone.CanonicalRuntime
open LfzkV2.Current
open Standalone.Application Standalone.ApplicationSetup Standalone.RuntimeAdaptive QueryRuntime
open Current.Application (FieldBackend)
open scoped Classical

variable {g : Standalone.Geometry} {F' C B Salt : Type}
variable [Field B] [Fintype B] [DecidableEq B] [Algebra (ZMod 2) B] [Fintype C]
variable {k s n t : ℕ}
variable (binary : BinaryPublic B)
variable (P : FieldBackend B k s n t)
variable (fmt : Format g F' binary.nPublic)
variable (cfg : RuntimeVerifier.Public (g := g) binary P (F' := F')
  (Base := fmt.Base) (Key := fmt.Key) (C := C) (Salt := Salt))
variable (binaryCount : fmt.binaryPublic = binary.nPublic)

abbrev Request := fmt.Request
abbrev Point := fmt.Point

/-- These callbacks are determined by the actual wire format. The other
fields retain the checked arithmetic and ideal challenge-reader setup. -/
def wirePublic : RuntimeVerifier.Public (g := g) binary P (F' := F')
    (Base := fmt.Base) (Key := fmt.Key) (C := C) (Salt := Salt) :=
  { cfg with
    openingBase := fmt.openingBase
    root := fmt.root }

def binaryRequest (bits : Fin binary.nPublic → Bool) (i : Fin fmt.binaryPublic) : F' :=
  cfg.binaryField.symm (Adapter.Circuit.bitValue (bits (Fin.cast binaryCount i)))

variable (metadata : fmt.RequestMetadata C)

def earlier (request : Request binary fmt) :=
  fmt.encoding (binaryRequest binary P fmt cfg binaryCount) metadata request

omit [Fintype C] in
/-- The complete runtime's two mandatory filling passes change no bytes
or caches of the canonical request encoder. -/
theorem encodings_eq (request : Request binary fmt) :
    RuntimeAdaptiveVerifier.encodings binary P (wirePublic binary P fmt cfg)
      (earlier binary P fmt cfg binaryCount metadata) request =
      earlier binary P fmt cfg binaryCount metadata request := by
  exact fmt.withBackendOpening_eq
    (binaryRequest binary P fmt cfg binaryCount) metadata request
    (RuntimeVerifier.first binary P cfg) cfg.binaryField cfg.rowDimension cfg.maskingDegree
    (RuntimeVerifier.productFits binary P cfg)

omit [Fintype C] [DecidableEq B] in
theorem hashPublic_replay (request : Request binary fmt) (initial : Digest)
    (proof : Replay.Output g F' (OpeningBody.Authentication g))
    (H : Point binary fmt → Digest × C) (index : ℕ) :
    fmt.hashPublic
      (((earlier binary P fmt cfg binaryCount metadata request).chain initial).point
        proof H index).context = some request.publicBits :=
  fmt.hashPublic_replay
    (binaryRequest binary P fmt cfg binaryCount) metadata request initial proof H index

abbrev FormatOutput := RuntimeAdaptiveVerifier.Output (g := g) (F' := F')
  (Request := Request binary fmt)

def batchingPoint (output : FormatOutput binary fmt) (H : Point binary fmt → Digest × C) :=
  (RuntimeAdaptiveVerifier.chain binary P (wirePublic binary P fmt cfg)
    (earlier binary P fmt cfg binaryCount metadata)).point output H g.batchingIndex.val

omit [Fintype C] in
/-- At the backend boundary the parsed public bits are precisely the chosen
request. In `Standalone.TaggedFormat` they are read from the first node's
key, which binds them before the commitment. -/
theorem batching_public (output : FormatOutput binary fmt)
    (H : Point binary fmt → Digest × C) :
    fmt.hashPublic
      (batchingPoint binary P fmt cfg binaryCount metadata output H).context =
      some output.request.publicBits := by
  unfold batchingPoint
  rw [RuntimeAdaptiveVerifier.point_eq,encodings_eq]
  exact hashPublic_replay binary P fmt cfg binaryCount metadata output.request
    cfg.initialLink output.proof H g.batchingIndex.val

variable (draw : C → RuntimeVerifier.RawSamples binary P (wirePublic binary P fmt cfg))
variable [Inhabited (RuntimeVerifier.Family binary P (wirePublic binary P fmt cfg)).Leaf]

omit [Fintype C] in
/-- Successful runtime decoding builds the application for the actual
request; an adversarially supplied decoded system is not part of this API. -/
theorem decoded_request (output : FormatOutput binary fmt)
    (H : Point binary fmt → Digest × C)
    (decoded : RuntimeVerifier.Decoded binary P (wirePublic binary P fmt cfg))
    (hdecode : RuntimeAdaptiveVerifier.decode binary P (wirePublic binary P fmt cfg)
      (earlier binary P fmt cfg binaryCount metadata) fmt.hashPublic draw output H = some decoded) :
    let point := batchingPoint binary P fmt cfg binaryCount metadata output H
    ApplicationPrefix.decodeChecked (binaryWithBits binary output.request.publicBits)
      cfg.packingDegree cfg.binaryField cfg.binaryDecode cfg.binaryNonzero
      cfg.fallback point (point.priorAnswers H) = some decoded.application := by
  have hs := (RuntimeAdaptiveVerifier.decode_spec binary P (wirePublic binary P fmt cfg)
    (earlier binary P fmt cfg binaryCount metadata) fmt.hashPublic draw output H decoded hdecode).1
  rw [BackendPath.parent_point] at hs
  have ha := (RuntimeAdaptiveStatement.statementAt_spec binary P (wirePublic binary P fmt cfg)
    fmt.hashPublic _ _ _ hs).1
  have hp := batching_public binary P fmt cfg binaryCount metadata output H
  have he : (((RuntimeAdaptiveVerifier.encodings binary P (wirePublic binary P fmt cfg)
      (earlier binary P fmt cfg binaryCount metadata) output.request).chain
        (wirePublic binary P fmt cfg).initialLink).point
      output.proof H g.batchingIndex.val) =
      batchingPoint binary P fmt cfg binaryCount metadata output H := by
    exact (RuntimeAdaptiveVerifier.point_eq binary P (wirePublic binary P fmt cfg)
      (earlier binary P fmt cfg binaryCount metadata) output H g.batchingIndex.val).symm
  rw [he] at ha
  rw [RequestedApplication.application_eq binary P (wirePublic binary P fmt cfg)
    fmt.hashPublic _ _ output.request.publicBits hp] at ha
  exact ha

omit [Fintype C] in
/-- The extracted candidate satisfies the circuit at the actual request's
public bits. The frontend payload is reconstructed from successful decoding
of this proof prefix; it is not supplied as a correctness certificate. -/
theorem decoded_true_at_request (output : FormatOutput binary fmt)
    (H : Point binary fmt → Digest × C)
    (decoded : RuntimeVerifier.Decoded binary P (wirePublic binary P fmt cfg))
    (hdecode : RuntimeAdaptiveVerifier.decode binary P (wirePublic binary P fmt cfg)
      (earlier binary P fmt cfg binaryCount metadata) fmt.hashPublic draw output H = some decoded)
    (w : WitnessSelection.Candidate B binary.Original)
    (htrue : decoded.application.True w) :
    let point := batchingPoint binary P fmt cfg binaryCount metadata output H
    let requested := binaryWithBits binary output.request.publicBits
    ∃ bd : BinaryData requested C,
      ApplicationPrefix.readBinary requested cfg.packingDegree cfg.binaryField cfg.binaryDecode
        cfg.binaryNonzero cfg.fallback point (point.priorAnswers H) = some bd ∧
      binary.circuit.Satisfies (ApplicationViews.inputs requested
        (ApplicationViews.binaryValues requested w)) := by
  let point := batchingPoint binary P fmt cfg binaryCount metadata output H
  let requested := binaryWithBits binary output.request.publicBits
  have hchecked := decoded_request binary P fmt cfg binaryCount metadata draw output H decoded hdecode
  obtain ⟨bd,hbinary,happlication⟩ := ApplicationPrefix.decodeChecked_spec
    requested cfg.packingDegree cfg.binaryField cfg.binaryDecode cfg.binaryNonzero
    cfg.fallback point (point.priorAnswers H) decoded.application hchecked
  exact ⟨bd,hbinary,RequestedApplication.checked_true binary
    output.request.publicBits bd decoded.application happlication w htrue⟩

end LfzkV2.Standalone.CanonicalRuntime
