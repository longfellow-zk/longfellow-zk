import LfzkV2.Standalone.ApplicationPrefix
import LfzkV2.Standalone.BackendChallenges
import LfzkV2.Standalone.BackendPath
import LfzkV2.Standalone.BackendBody
import LfzkV2.Standalone.OpeningBody

/-! The standalone runtime verifier's public configuration
(`Current.RuntimeVerifier` for one field). Public setup contains the trusted
circuit, field representation, challenge decoders and opening packet
encoder. The application system, affine rows, payloads and opening are
reconstructed by the decoder; no execution certificate is a parameter. -/
noncomputable section
namespace LfzkV2.Standalone.RuntimeVerifier
open LfzkV2.Current Standalone.ApplicationSetup RecursivePolygero SumcheckV2
open Current.Application (FieldBackend FieldBackend.participant FieldBackend.indexed)
open Merkle Merkle.MH Merkle.RandomOracle
open scoped Classical

variable {g : Standalone.Geometry} {F' Base Key C B Salt : Type}
variable [Field B] [Fintype B] [DecidableEq B] [Algebra (ZMod 2) B]
variable {k s n t : ℕ}
variable (binary : BinaryPublic B)
variable (P : FieldBackend B k s n t)

abbrev Authentication := OpeningBody.Authentication g
abbrev Block := Base × ProtocolWrites.Fresh g F'
abbrev Output := Replay.Output g F' (Authentication (g := g))
abbrev Point := Replay.Point g F' (Authentication (g := g)) Key (Block (g := g) (F' := F') (Base := Base))

/-- Public algebra and representation, not a decoded system or a claim that
an adversarial proof follows the verifier. Uniformity of the challenge
decoders belongs to the stated ideal-XOF model. -/
structure Public where
  card : Fintype.card B = Adapter.Mdoc.binaryOrder
  packingDegree : g.packingDegree = binary.degree
  binaryField : F' ≃ B
  binaryDecode : C → ℕ → B
  binaryNonzero : C → Linear.TerminalSampling.Nonzero B
  fingerprintBinary : C → WitnessSelection.Coins B binary.Original
  fallback : C
  countBinary : ℕ
  rowDimension : g.rowDimension = k
  maskingDegree : g.maskingDegree = s
  binaryRows : g.dataRows = P.backend.nw
  openings : g.openings = t
  columns : g.columns = n
  openingPositive : 0 < t
  openingBase : Response g F' → Base
  initialLink : Digest
  root : Key → Digest
  bindSalt : Key → Fin n → MerkleNonce → Salt
  sample : C → (Fin t ↪ Fin n)

variable (cfg : Public (g := g) binary P (F' := F') (Base := Base) (Key := Key) (C := C) (Salt := Salt))

include cfg in
omit [DecidableEq B] in
theorem productFits : 2*k ≤ n := by
  simpa only [cfg.rowDimension,cfg.columns] using g.productFits

include cfg in
omit [DecidableEq B] in
theorem rowPositive : 0 < k := by
  have h := g.openings_lt
  rw [cfg.rowDimension] at h
  omega

/-- Field evaluations in the batching answer. -/
abbrev RawSamples := Fin (Current.BackendChallenges.size cfg.countBinary P.backend.nw P.backend.s) → B

/-- The runtime batching codec from raw typed XOF samples: equation indices,
physical row order and evaluation interpolation are fixed here. -/
def batchingDecoder (draw : C → RawSamples binary P cfg) : C →
    JointResponse.Coin (P.indexed cfg.countBinary).participant :=
  fun answer => Current.BackendChallenges.fieldEquiv P cfg.countBinary
    (rowPositive binary P cfg) (draw answer)

abbrev first := P.indexed cfg.countBinary
abbrev Family := Joint.Single.family (first binary P cfg).participant

/-- The opening boundary contains the complete H/Z arrays. Its base is the
encoding of those same writes, and its fresh component is their cache. -/
def openingWire (responses : Response g F') : Block (g := g) (F' := F') (Base := Base) :=
  (cfg.openingBase responses,{ responses := some responses })

def responses (proof : Output (g := g) (F' := F')) :=
  BackendVerifier.responses (first binary P cfg) cfg.binaryField
    cfg.rowDimension cfg.maskingDegree (productFits binary P cfg) proof

def encodeResponses := BackendVerifier.encodeResponses (first binary P cfg)
  cfg.binaryField cfg.rowDimension cfg.maskingDegree (productFits binary P cfg) (openingWire binary P cfg)

omit [DecidableEq B] in
theorem openingWire_injective : Function.Injective (openingWire binary P cfg) := by
  intro first second h
  exact Option.some.inj (congrArg (fun block => block.2.responses) h)

/-- The participant payload is retained by the boundary encoder. -/
theorem encodeResponses_injective : Function.Injective (encodeResponses binary P cfg) :=
  BackendVerifier.encodeResponses_injective (first binary P cfg)
    cfg.binaryField cfg.rowDimension cfg.maskingDegree (productFits binary P cfg)
    (openingWire binary P cfg) (openingWire_injective binary P cfg)

abbrev System := Application.System B (Fin binary.degree) (Fin binary.words) binary.Slot binary.Pad
  binary.Original C

/-- The successful runtime decode carries the constructed affine statement
and the actual query-indexed opening. It contains no execution proof. -/
structure Decoded where
  application : System binary (C := C)
  statement : Application.StatementData application (first binary P cfg)
  claim : OpeningClaim n Salt (Family binary P cfg).Leaf Digest
  coin : JointResponse.Coin (first binary P cfg).participant
  query : LigeroFamily.QuerySet n t

/-- The total compiler's fixed algebraic fallback; no accepted decoding can
select this branch. -/
def zeroStatement : JointResponse.Statement (first binary P cfg).participant :=
  ⟨fun _ _ _ _ => 0,fun _ => 0⟩

def queryDecoder (answer : C) : LigeroFamily.QuerySet n t := OrderedOpening.query (cfg.sample answer)

def wireResponses (response : JointResponse.Response (first binary P cfg).participant) : Response g F' :=
  (BackendVerifier.responsesEquiv (first binary P cfg) cfg.binaryField cfg.rowDimension cfg.maskingDegree
    (RuntimeVerifier.productFits binary P cfg)).symm response

end LfzkV2.Standalone.RuntimeVerifier
