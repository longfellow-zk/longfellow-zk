import LfzkV2.Standalone.StrandAuthentication
import LfzkV2.Current.StrandSampling
import LfzkV2.Current.StrandDecoder
import LfzkV2.Standalone.Replay

/-! The one-field part of `Current.StrandDecoder`; the generic part is imported. -/
noncomputable section
namespace LfzkV2.Standalone.StrandDecoder
open LfzkV2.Current
open Current.Application (FieldBackend FieldBackend.participant FieldBackend.indexed)
open Standalone.Application Standalone.ApplicationSetup CanonicalPrefix Merkle.RandomOracle TranscriptV2
open scoped Classical
open LfzkV2.Current.StrandDecoder
section Runtime
variable {g : Standalone.Geometry} {F' : Type} {Key C B Salt Request : Type}
variable [Field B] [Fintype B] [DecidableEq B] [Algebra (ZMod 2) B]
variable {k s n t capacity blocks : ℕ}
variable (binary : BinaryPublic B)
variable (P : FieldBackend B k s n t)
variable (cfg : RuntimeVerifier.Public (g := g) binary P (F' := F')
  (Base := BoundedBytes capacity) (Key := Key) (C := C) (Salt := Salt))
local notation "Point" => RuntimeVerifier.Point (g := g) (F' := F')
  (Base := BoundedBytes capacity) (Key := Key)
local notation "Output" => RuntimeAdaptiveVerifier.Output (g := g) (F' := F') (Request := Request)
variable (earlier : Request → Replay.Encoding g F' (RuntimeVerifier.Authentication (g := g)) Key
  (RuntimeVerifier.Block (g := g) (F' := F') (Base := BoundedBytes capacity)) C)
variable (wire : NodeWire) (bodyCodec : WholeCodec (Body g F' (RuntimeVerifier.Authentication (g := g))))
variable {Values Unused : RuntimeVerifier.Point (g := g) (F' := F')
  (Base := BoundedBytes capacity) (Key := Key) → Type}
variable (factor : (point : RuntimeVerifier.Point (g := g) (F' := F')
  (Base := BoundedBytes capacity) (Key := Key)) → C ≃ Values point × Unused point)
variable [∀ point, Fintype (Values point)] [∀ point, Nonempty (Values point)]
variable (sample : (point : RuntimeVerifier.Point (g := g) (F' := F')
  (Base := BoundedBytes capacity) (Key := Key)) → Tree Strand.Word Digest (Option (Values point)) blocks)
variable (fiber : (point : RuntimeVerifier.Point (g := g) (F' := F')
  (Base := BoundedBytes capacity) (Key := Key)) → ℕ)
variable (uniform : ∀ point value,
  (Finset.univ.filter fun stream => ((sample point).run stream).1 = some value).card = fiber point)
variable (hashPublic : Key → Option (Fin binary.nPublic → Bool))
variable (draw : C → RuntimeVerifier.RawSamples binary P cfg)
variable [Inhabited (RuntimeVerifier.Family binary P cfg).Leaf]
local notation "history" => StrandRuntime.history wire bodyCodec
local notation "M" => RuntimeAdaptiveVerifier.chain binary P cfg earlier
local notation "read" => fun point => StrandSampling.read (factor point) cfg.fallback (sample point)
local notation "physical" => StrandVerifier.oracle binary P cfg wire bodyCodec read

/-- Equality of the actual requested rows on successful reads suffices for
the complete runtime decoder and every replay point, including the final-seal
input. No statement parser, plan congruence, or execution certificate is added
as a premise. The supplied row identities are deterministic coupling facts. -/
theorem decode_and_path (output : Output) (SHA : Strand.Oracle) (H : Point → Digest × C)
    (residual : Point → Fin (Fintype.card (Strand.Word → Digest)))
    (links : ∀ i : Fin g.roles.length,
      let point := (M).point output (physical SHA) i.val
      SHA (history point).input.encode = (H point).1)
    (rows : ∀ i : Fin g.roles.length,
      let point := (M).point output (physical SHA) i.val
      (fun counter => SHA (Strand.Input.prf (history point).id
        (SHA (history point).input.encode) counter).encode) =
        ((StrandSampling.componentEquiv (factor point) (fun stream => ((sample point).run stream).1)
          (fiber point) (uniform point)).symm ((H point).2,residual point)).1)
    (success : StrandVerifier.samplersSucceeded binary P cfg earlier wire bodyCodec read output SHA) :
    RuntimeAdaptiveVerifier.decode binary P cfg earlier hashPublic draw output (physical SHA) =
        RuntimeAdaptiveVerifier.decode binary P cfg earlier hashPublic draw output
          (normalizedOracle factor cfg.fallback H) ∧
      ∀ index ≤ g.roles.length, (M).point output (physical SHA) index =
        (M).point output (normalizedOracle factor cfg.fallback H) index := by
  have answers index (within : index < g.roles.length) :
      physical SHA ((M).point output (physical SHA) index) =
        normalizedOracle factor cfg.fallback H ((M).point output (physical SHA) index) :=
    oracle_eq factor cfg.fallback history sample SHA H _ _ (uniform _)
      (residual ((M).point output (physical SHA) index))
      (links ⟨index,within⟩) (rows ⟨index,within⟩) (success ⟨index,within⟩)
  refine ⟨StrandAuthentication.decode_congr binary P cfg earlier hashPublic draw
    output (physical SHA) (normalizedOracle factor cfg.fallback H) answers,?_⟩
  intro index within
  apply congrArg (M).input
  exact (M).replay_congr_prefix output (physical SHA) (normalizedOracle factor cfg.fallback H) index
    (fun j before => answers j (by omega))

end Runtime
end LfzkV2.Standalone.StrandDecoder
