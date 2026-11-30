import LfzkV2.Standalone.RuntimeAdaptiveVerifier
import LfzkV2.Standalone.StrandRuntime
import Bcs.Indexed
import LfzkV2.Current.BackendPrefix

/-! The adaptive runtime verifier with SHA-strand finalization. Application
decoding, affine statements and tuple authentication reuse the existing
runtime checks. Only the transcript oracle and complete-proof seal differ.
Sampler failure is rejecting, so mathematical failure padding never supplies
an accepted runtime challenge. The complete soundness composition additionally
needs the concrete role samplers and the shared first-fingerprint extractor. -/
noncomputable section
namespace LfzkV2.Standalone.StrandVerifier
open LfzkV2.Current
open Current.Application (FieldBackend FieldBackend.participant FieldBackend.indexed)
open Standalone.Application Standalone.ApplicationSetup CanonicalPrefix
open Merkle.RandomOracle
open scoped Classical

variable {g : Standalone.Geometry} {F' : Type} {Key C B Salt Enc Request : Type}
variable [Field B] [Fintype B] [DecidableEq B] [Algebra (ZMod 2) B]
variable {k s n t capacity blocks : ℕ}
variable (binary : BinaryPublic B)
variable (P : FieldBackend B k s n t)
variable (cfg : RuntimeVerifier.Public (g := g) binary P (F' := F')
  (Base := BoundedBytes capacity) (Key := Key) (C := C) (Salt := Salt))
variable (earlier : Request → Replay.Encoding g F' (RuntimeVerifier.Authentication (g := g)) Key
  (RuntimeVerifier.Block (g := g) (F' := F') (Base := BoundedBytes capacity)) C)
variable (wire : NodeWire) (bodyCodec : WholeCodec (Body g F' (RuntimeVerifier.Authentication (g := g))))
variable (sample : RuntimeVerifier.Point (g := g) (F' := F')
  (Base := BoundedBytes capacity) (Key := Key) →
    Tree TranscriptV2.Strand.Word Digest (Option C) blocks)

local notation "Point" => RuntimeVerifier.Point (g := g) (F' := F')
  (Base := BoundedBytes capacity) (Key := Key)
local notation "Output" => RuntimeAdaptiveVerifier.Output (g := g) (F' := F') (Request := Request)
local notation "Decoded" => RuntimeVerifier.Decoded binary P cfg
local notation "M" => RuntimeAdaptiveVerifier.chain binary P cfg earlier
local notation "history" => StrandRuntime.history wire bodyCodec

/-- Replaying the physical sampler determines the original typed runtime
answers. Unused failure values are harmless because `samplersSucceeded`
is checked on every ordinary boundary before accepting. -/
def oracle (G : TranscriptV2.Strand.Oracle) : Point → Digest × C :=
  TranscriptV2.StrandVerifier.oracle history sample cfg.fallback G

def samplersSucceeded (output : Output) (G : TranscriptV2.Strand.Oracle) : Prop :=
  ∀ i : Fin g.roles.length, TranscriptV2.StrandVerifier.sampled history sample G
    ((M).point output (oracle binary P cfg wire bodyCodec sample G) i.val)

/-- The stored final seal is a challenge of the final node, not that node's
hash. The node is reconstructed from the actual submitted complete body. -/
def finalSealAddress (output : Output) (G : TranscriptV2.Strand.Oracle) : Bytes :=
  (TranscriptV2.Strand.Input.prf
    (history ((M).finalSealPoint output (oracle binary P cfg wire bodyCodec sample G))).id
    (G (history ((M).finalSealPoint output (oracle binary P cfg wire bodyCodec sample G))).input.encode) 0).encode

def finalSeal (output : Output) (G : TranscriptV2.Strand.Oracle) : Digest :=
  G (finalSealAddress binary P cfg earlier wire bodyCodec sample output G)

variable (hashPublic : Key → Option (Fin binary.nPublic → Bool))
variable (draw : C → RuntimeVerifier.RawSamples binary P cfg)
variable [Inhabited (RuntimeVerifier.Family binary P cfg).Leaf]
variable (codec : Merkle.Indexed.Codec Salt (RuntimeVerifier.Family binary P cfg).Leaf Digest Enc)

def prefixZeros (output : Output) : Prop :=
  BackendPrefix.Zero (RuntimeVerifier.first binary P cfg).participant
    (RuntimeVerifier.responses binary P cfg output.proof)

def Checks (SHA : Bytes → Digest) (merkleInput : Enc → Bytes) (output : Output)
    (decoded : Decoded) : Prop :=
  let e := RuntimeAdaptiveVerifier.encodings binary P cfg earlier output.request
  let key := e.context output.proof
  samplersSucceeded binary P cfg earlier wire bodyCodec sample output SHA ∧
  cfg.root key = output.proof.body.commitment ∧
  ((RuntimeVerifier.Family binary P cfg).compiler cfg.openingPositive).AcceptsIndexed
    (codec.withOracle (SHA ∘ merkleInput))
    ((Joint.Single.statementEquiv _).symm decoded.statement.statement) (cfg.root key)
    ((Joint.Single.coinEquiv _).symm decoded.coin)
    ((Joint.Single.responseEquiv _).symm (RuntimeVerifier.responses binary P cfg output.proof))
    decoded.query decoded.claim ∧
  finalSeal binary P cfg earlier wire bodyCodec sample output SHA = output.proof.finalSeal ∧
  prefixZeros binary P cfg output

def verify (SHA : Bytes → Digest) (merkleInput : Enc → Bytes) (output : Output) : Bool :=
  match RuntimeAdaptiveVerifier.decode binary P cfg earlier hashPublic draw output
      (oracle binary P cfg wire bodyCodec sample SHA) with
  | none => false
  | some decoded => decide (Checks binary P cfg earlier wire bodyCodec sample codec SHA merkleInput output decoded)

theorem verify_true_iff (SHA : Bytes → Digest) (merkleInput : Enc → Bytes) (output : Output) :
    verify binary P cfg earlier wire bodyCodec sample hashPublic draw codec SHA merkleInput output = true ↔
      ∃ decoded, RuntimeAdaptiveVerifier.decode binary P cfg earlier hashPublic draw output
        (oracle binary P cfg wire bodyCodec sample SHA) = some decoded ∧
          Checks binary P cfg earlier wire bodyCodec sample codec SHA merkleInput output decoded := by
  unfold verify
  cases decoded : RuntimeAdaptiveVerifier.decode binary P cfg earlier hashPublic draw output
      (oracle binary P cfg wire bodyCodec sample SHA) with
  | none => simp only [Bool.false_eq_true,reduceCtorEq,false_and,exists_false]
  | some value => simp only [decide_eq_true_eq,Option.some.injEq,exists_eq_left']

end LfzkV2.Standalone.StrandVerifier
