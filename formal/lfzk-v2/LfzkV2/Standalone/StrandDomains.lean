import LfzkV2.Current.OracleDomain
import LfzkV2.Standalone.StrandAuthentication
import LfzkV2.Standalone.SHAOracle
import LfzkV2.Current.MdocIdentifiers
import LfzkV2.Current.StrandDomains
import LfzkV2.Standalone.Replay

/-! The one-field part of `Current.StrandDomains`; the generic part is imported. -/
namespace LfzkV2.Standalone.StrandDomains
open LfzkV2.Current
open Current.Application (FieldBackend FieldBackend.participant FieldBackend.indexed)
open TranscriptV2 Merkle.RandomOracle OracleDomain
open scoped Classical
open LfzkV2.Current.StrandDomains

section Runtime
open Standalone.Application Standalone.ApplicationSetup CanonicalPrefix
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
  (Base := BoundedBytes capacity) (Key := Key) → Tree Strand.Word Digest (Option C) blocks)
variable [Inhabited Salt] [Inhabited (RuntimeVerifier.Family binary P cfg).Leaf]
variable (codec : Merkle.Indexed.Codec Salt (RuntimeVerifier.Family binary P cfg).Leaf Digest Enc)
variable (merkleInput : Enc → Bytes)
variable (leaf : ∀ value, protocol (merkleInput (codec.leafEnc value)))
variable (node : ∀ index value, protocol (merkleInput (codec.nodeEnc index value)))

include leaf node in
theorem replay (output : RuntimeAdaptiveVerifier.Output (g := g) (F' := F') (Request := Request)) :
    UsesOnly protocol (StrandAuthentication.replay binary P cfg earlier wire bodyCodec sample codec merkleInput output) := by
  apply complete _ _ _ _ _ _
  intro annotated
  exact ((indexed_check codec (fun input => protocol (merkleInput input)) leaf node _ _ _ _).map _).mapQueries
    merkleInput (fun _ member => member)

end Runtime

end LfzkV2.Standalone.StrandDomains
