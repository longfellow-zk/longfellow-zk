import LfzkV2.Standalone.RuntimeAdaptive

/-! The standalone runtime decoder (`Current.RuntimeAdaptiveVerifier` for one field): one concrete runtime decoder for adaptively chosen public values. The
chosen encoding determines the path, while every statement is reconstructed
from its actual bound prefix. Requests are not unioned as fixed-public events. -/
noncomputable section
namespace LfzkV2.Standalone.RuntimeAdaptiveVerifier
open LfzkV2.Current
open Standalone.ApplicationSetup RecursivePolygero SumcheckV2
open Current.Application (FieldBackend FieldBackend.participant FieldBackend.indexed)
open Merkle Merkle.MH Merkle.RandomOracle
open scoped Classical

variable {g : Standalone.Geometry} {F' : Type} {Base Key C B Salt Request : Type}
variable [Field B] [Fintype B] [DecidableEq B] [Algebra (ZMod 2) B] [Fintype C]
variable {k s n t : ℕ}
variable (binary : BinaryPublic B)
variable (P : FieldBackend B k s n t)
variable (cfg : RuntimeVerifier.Public (g := g) binary P (F' := F')
  (Base := Base) (Key := Key) (C := C) (Salt := Salt))
local notation "Point" => RuntimeVerifier.Point (g := g) (F' := F')
  (Base := Base) (Key := Key)
local notation "Proof" => RuntimeVerifier.Output (g := g) (F' := F')
local notation "First" => RuntimeVerifier.first binary P cfg
local notation "Decoded" => RuntimeVerifier.Decoded binary P cfg

abbrev Output := RuntimeAdaptive.Output (g := g) (F' := F')
  (Auth := RuntimeVerifier.Authentication (g := g)) (Request := Request)

variable (earlier : Request → Replay.Encoding g F' (RuntimeVerifier.Authentication (g := g)) Key
  (RuntimeVerifier.Block (g := g) (F' := F') (Base := Base)) C)

/-- Fresh message caches and the complete joint opening response are assigned
by the complete proof encoder; they are not independent correspondence inputs. -/
def encodings (request : Request) :=
  (earlier request).withProtocolWrites.withOpening (RuntimeVerifier.responses binary P cfg)
    (RuntimeVerifier.encodeResponses binary P cfg)

def chain := RuntimeAdaptive.chain (encodings binary P cfg earlier) cfg.initialLink

omit [Fintype C] in
theorem point_eq (output : Output (g := g) (F' := F') (Request := Request))
    (H : Point → Digest × C) (index : ℕ) :
    (chain binary P cfg earlier).point output H index =
      (((encodings binary P cfg earlier output.request).chain cfg.initialLink).point output.proof H index) :=
  RuntimeAdaptive.point_eq _ _ output H index

omit [Fintype C] in
theorem finalSealPoint_eq (output : Output (g := g) (F' := F') (Request := Request))
    (H : Point → Digest × C) :
    (chain binary P cfg earlier).finalSealPoint output H =
      ((encodings binary P cfg earlier output.request).chain cfg.initialLink).finalSealPoint output.proof H :=
  point_eq binary P cfg earlier output H g.roles.length

variable (hashPublic : Key → Option (Fin binary.nPublic → Bool))
variable (draw : C → RuntimeVerifier.RawSamples binary P cfg)
variable [Inhabited (RuntimeVerifier.Family binary P cfg).Leaf]

/-- The actual backend prefix chooses the public values. The indexed tuple
opening uses the same shared opening answer and transmitted H/Z arrays. -/
def decode (output : Output (g := g) (F' := F') (Request := Request))
    (H : Point → Digest × C) : Option Decoded := do
  let e := encodings binary P cfg earlier output.request
  let parent := BackendPath.parent e cfg.initialLink output.proof H g.batchingIndex
  let data ← RuntimeAdaptive.statementAt binary P cfg hashPublic
    parent.point (parent.point.priorAnswers H)
  let indices := cfg.sample (H ((e.chain cfg.initialLink).point output.proof H g.openingIndex.val)).2
  let raw := OpeningBody.raw (First).participant cfg.binaryField cfg.binaryRows cfg.openings output.proof
  let claim ← OrderedOpening.decode (cfg.bindSalt (e.context output.proof)) indices raw
  pure {
    application := data.1
    statement := data.2
    claim := claim
    coin := RuntimeVerifier.batchingDecoder binary P cfg draw (H parent.point).2
    query := OrderedOpening.query indices }

omit [Fintype C] in
/-- All retained late values follow from the successful global reader and
actual replay; no fixed-public execution is supplied by a caller. -/
theorem decode_spec (output : Output (g := g) (F' := F') (Request := Request))
    (H : Point → Digest × C) (decoded : Decoded)
    (h : decode binary P cfg earlier hashPublic draw output H = some decoded) :
    let e := encodings binary P cfg earlier output.request
    let parent := BackendPath.parent e cfg.initialLink output.proof H g.batchingIndex
    let indices := cfg.sample (H ((e.chain cfg.initialLink).point output.proof H g.openingIndex.val)).2
    RuntimeAdaptive.statementAt binary P cfg hashPublic
      parent.point (parent.point.priorAnswers H) = some ⟨decoded.application,decoded.statement⟩ ∧
    OrderedOpening.decode (cfg.bindSalt (e.context output.proof)) indices
      (OpeningBody.raw (First).participant cfg.binaryField cfg.binaryRows cfg.openings output.proof) = some decoded.claim ∧
    decoded.coin = RuntimeVerifier.batchingDecoder binary P cfg draw (H parent.point).2 ∧
    decoded.query = OrderedOpening.query indices := by
  let e := encodings binary P cfg earlier output.request
  let parent := BackendPath.parent e cfg.initialLink output.proof H g.batchingIndex
  let indices := cfg.sample (H ((e.chain cfg.initialLink).point output.proof H g.openingIndex.val)).2
  let raw := OpeningBody.raw (First).participant cfg.binaryField cfg.binaryRows cfg.openings output.proof
  change Option.bind (RuntimeAdaptive.statementAt binary P cfg hashPublic
      parent.point (parent.point.priorAnswers H))
    (fun data => Option.bind (OrderedOpening.decode (cfg.bindSalt (e.context output.proof)) indices raw)
      (fun claim => some ⟨data.1,data.2,claim,
        RuntimeVerifier.batchingDecoder binary P cfg draw (H parent.point).2,
        OrderedOpening.query indices⟩)) = some decoded at h
  cases hs : RuntimeAdaptive.statementAt binary P cfg hashPublic
      parent.point (parent.point.priorAnswers H) with
  | none => simp only [hs,Option.bind_none] at h; contradiction
  | some data =>
      cases hc : OrderedOpening.decode (cfg.bindSalt (e.context output.proof)) indices raw with
      | none => simp only [hs,hc,Option.bind_some,Option.bind_none] at h; contradiction
      | some claim =>
          simp only [hs,hc,Option.bind_some] at h
          cases Option.some.inj h
          exact ⟨hs,hc,rfl,rfl⟩

end LfzkV2.Standalone.RuntimeAdaptiveVerifier
