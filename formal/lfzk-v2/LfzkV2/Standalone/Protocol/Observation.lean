import LfzkV2.Standalone.StrandAuthentication
import LfzkV2.Joint.Indexed
import LfzkV2.Current.Protocol.Execution
import LfzkV2.Current.Protocol.Observation
import LfzkV2.Standalone.Replay

/-! The one-field part of `Current.Protocol.Observation`; the generic part is imported. -/
noncomputable section
namespace LfzkV2.Standalone.Protocol.Observation
open LfzkV2.Current
open Current.Application (FieldBackend FieldBackend.participant FieldBackend.indexed)
open Standalone.Application Standalone.ApplicationSetup CanonicalPrefix
open Merkle Merkle.Indexed Merkle.RandomOracle TranscriptV2
open Protocol.Execution
open scoped Classical
open LfzkV2.Current.Protocol.Observation
section Tuple
variable {Key Out Result Salt : Type} {k s n t : ℕ}
variable (binary : Joint.Participant k s n t)
variable (codec : Codec Salt (Joint.Single.family binary).Leaf Digest Bytes)
variable (dec : RoleDecoders codec)
variable [Inhabited (Joint.Single.family binary).Leaf]

/-- One extracted tuple supplies both field participants. This is a pure
function of the context's actual raw cut, not of later verifier queries. -/
def extracted (root : Key → Digest)
    (view : View Out Result Key) (key : Key) :
    JointResponse.Oracle binary :=
  Joint.Single.oracleEquiv binary
    ((Joint.Single.family binary).indexedOracle dec (root key) (view.cuts key))

end Tuple

section Runtime
variable {g : Standalone.Geometry} {F' : Type} {Key C B Salt Enc Request Context Result : Type}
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
  (Base := BoundedBytes capacity) (Key := Key) → Tree Strand.Word Digest (Option C) blocks)
variable [Inhabited Salt] [Inhabited (RuntimeVerifier.Family binary P cfg).Leaf]
variable (codec : Merkle.Indexed.Codec Salt (RuntimeVerifier.Family binary P cfg).Leaf Digest Enc)
variable (merkleInput : Enc → Bytes)
variable (hashPublic : Key → Option (Fin binary.nPublic → Bool))
variable (draw : C → RuntimeVerifier.RawSamples binary P cfg)
local notation "Output" => RuntimeAdaptiveVerifier.Output (g := g) (F' := F') (Request := Request)
local notation "Annotated" => RuntimeAdaptiveMerkle.Annotated (g := g) (F' := F') (Base := BoundedBytes capacity) (Key := Key) (C := C) (Request := Request)
local notation "fullReplay" => StrandAuthentication.replay binary P cfg earlier wire bodyCodec sample codec merkleInput

/-- The decoded application is recovered from the same recorded trace as
acceptance, so observing extraction failure needs no additional oracle reads. -/
def decoded (view : View Output Result Context) :=
  RuntimeAdaptiveVerifier.decode binary P cfg earlier hashPublic draw view.original.1
    (StrandVerifier.oracle binary P cfg wire bodyCodec sample (complete view.verifier.2))

/-- Decoding depends only on the verifier trace. Its retained result and
application bookkeeping need no equality conversion. -/
theorem decoded_of_trace (view : View Output Result Context) (SHA : Bytes → Digest)
    (replayed : view.verifier.2 = ((fullReplay view.original.1).run SHA).2) :
    decoded binary P cfg earlier wire bodyCodec sample hashPublic draw view =
      RuntimeAdaptiveVerifier.decode binary P cfg earlier hashPublic draw view.original.1
        (StrandVerifier.oracle binary P cfg wire bodyCodec sample SHA) := by
  unfold decoded
  rw [replayed]
  exact (StrandAuthentication.decode_raw_congr binary P cfg earlier wire bodyCodec sample codec merkleInput
    hashPublic draw view.original.1 SHA (complete ((fullReplay view.original.1).run SHA).2)
    (complete_run_agrees (fullReplay view.original.1) SHA)).symm

theorem decoded_actual (output : Output) (SHA : Bytes → Digest)
    (original : List (Bytes × Digest)) (cuts : Context → List (Bytes × Digest)) :
    decoded binary P cfg earlier wire bodyCodec sample hashPublic draw
        { original := (output,original), verifier := (fullReplay output).run SHA, cuts := cuts } =
      RuntimeAdaptiveVerifier.decode binary P cfg earlier hashPublic draw output
        (StrandVerifier.oracle binary P cfg wire bodyCodec sample SHA) :=
  decoded_of_trace binary P cfg earlier wire bodyCodec sample codec merkleInput hashPublic draw
    _ SHA rfl

/-- Actual runtime acceptance read from the submitted proof and complete
verifier observation. This invokes the existing verifier, including tuple
Merkle authentication and the final seal, against the trace completion. -/
def decision (view : View Output Result Context) : Bool :=
  StrandVerifier.verify binary P cfg earlier wire bodyCodec sample hashPublic draw codec
    (complete view.verifier.2) merkleInput view.original.1

/-- Acceptance uses the same trace completion as decoding. -/
theorem decision_of_trace (view : View Output Result Context) (SHA : Bytes → Digest)
    (replayed : view.verifier.2 = ((fullReplay view.original.1).run SHA).2) :
    decision binary P cfg earlier wire bodyCodec sample codec merkleInput hashPublic draw view =
      StrandVerifier.verify binary P cfg earlier wire bodyCodec sample hashPublic draw codec
        SHA merkleInput view.original.1 := by
  unfold decision
  rw [replayed]
  exact (StrandAuthentication.verify_congr binary P cfg earlier wire bodyCodec sample codec merkleInput
    hashPublic draw view.original.1 SHA (complete ((fullReplay view.original.1).run SHA).2)
    (complete_run_agrees (fullReplay view.original.1) SHA)).symm

theorem decision_actual (output : Output) (SHA : Bytes → Digest)
    (original : List (Bytes × Digest)) (cuts : Context → List (Bytes × Digest)) :
    decision binary P cfg earlier wire bodyCodec sample codec merkleInput hashPublic draw
      { original := (output,original), verifier := (fullReplay output).run SHA, cuts := cuts } =
        StrandVerifier.verify binary P cfg earlier wire bodyCodec sample hashPublic draw codec
          SHA merkleInput output :=
  decision_of_trace binary P cfg earlier wire bodyCodec sample codec merkleInput hashPublic draw
    _ SHA rfl

end Runtime
end LfzkV2.Standalone.Protocol.Observation
