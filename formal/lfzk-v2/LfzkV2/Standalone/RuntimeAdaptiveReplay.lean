import LfzkV2.Standalone.RuntimeAdaptiveViews
import LfzkV2.Standalone.ApplicationViewFrontend

/-! Successful late adaptive parsing reconstructs each earlier local frontend
view of the standalone proof (`Current.RuntimeAdaptiveReplay` for one field).
The public bits are recovered from the same bound prefix, and unavailable
future prover messages are completed only by the existing partial parser. -/
noncomputable section
namespace LfzkV2.Standalone.RuntimeAdaptiveReplay
open LfzkV2.Current
open Standalone.ApplicationSetup Standalone.ApplicationViews Standalone.RuntimeAdaptive
open Current.Application (FieldBackend)
open scoped Classical

variable {g : Standalone.Geometry} {F' Base Key C B Salt Oracle : Type}
variable [Field B] [Fintype B] [DecidableEq B] [Algebra (ZMod 2) B] [Fintype C]
variable {k s n t : ℕ}
variable (binary : BinaryPublic B)
variable (P : FieldBackend B k s n t)
variable (cfg : RuntimeVerifier.Public (g := g) binary P (F' := F')
  (Base := Base) (Key := Key) (C := C) (Salt := Salt))
variable (S : RuntimeSource.Source (g := g) (F' := F') (Base := Base) (Key := Key) (C := C) binary
  (Oracle := Oracle))
variable (laws : RuntimeSource.SamplerLaws binary P cfg S)
variable (hashPublic : Key → Option (Fin binary.nPublic → Bool))
variable (binaryTemplate : FrontendSchedule.Plan B binary.circuit)
variable (binaryFits : binaryTemplate.capacity ≤ laws.binaryCapacity)
variable (e : Replay.Encoding g F' (RuntimeVerifier.Authentication (g := g)) Key
  (Base × ProtocolWrites.Fresh g F') C)
variable (initialLink : Digest)
variable (proof : Replay.Output g F' (RuntimeVerifier.Authentication (g := g)))
variable (H : RuntimeVerifier.Point (g := g) (F' := F') (Base := Base) (Key := Key) → Digest × C)

omit [Fintype B] [DecidableEq B] [Fintype C] in
/-- The public bits are read from the key, so every replay prefix reads the
same value. -/
theorem publics_replay_eq (n m : ℕ) :
    RuntimeAdaptiveViews.publics binary hashPublic ((e.chain initialLink).point proof H n) =
      RuntimeAdaptiveViews.publics binary hashPublic ((e.chain initialLink).point proof H m) := by
  unfold RuntimeAdaptiveViews.publics
  rw [e.point_context initialLink proof H n,e.point_context initialLink proof H m]

theorem binaryRead_from_late
    (n m : ℕ) (hn : n ≤ g.roles.length) (hm : m ≤ g.roles.length)
    (hpn : g.binaryStart ≤ n) (hnm : n < m)
    (bits : Fin binary.nPublic → Bool)
    (hpublic : RuntimeAdaptiveViews.publics binary hashPublic
      ((e.chain initialLink).point proof H m) = some bits)
    (bd : BinaryData (binaryWithBits binary bits) C)
    (hbinary : ApplicationPrefix.readBinary (binaryWithBits binary bits) cfg.packingDegree
      cfg.binaryField cfg.binaryDecode cfg.binaryNonzero cfg.fallback ((e.chain initialLink).point proof H m)
      (((e.chain initialLink).point proof H m).priorAnswers H) = some bd) :
    ∃ early,
      RuntimeAdaptiveViews.readBinaryView binary P cfg S laws hashPublic binaryTemplate binaryFits
          ((e.chain initialLink).point proof H n) (((e.chain initialLink).point proof H n).priorAnswers H) =
        some (binaryViewOfPayload (binaryWithBits binary bits) binaryTemplate
          laws.binaryCapacity cfg.binaryDecode cfg.binaryNonzero laws.binaryDecoder
          binaryFits cfg.fallback early) ∧
      ∀ role, FrontendReplay.queryIndex binary.circuit role 0 ≤ n-g.binaryStart →
        Layered.Replay.layerMessage binary.circuit early role =
          Layered.Replay.layerMessage binary.circuit bd.payload role := by
  have hs := ApplicationPrefix.readBinary_spec (binaryWithBits binary bits) cfg.packingDegree cfg.binaryField
    cfg.binaryDecode cfg.binaryNonzero cfg.fallback _ _ bd hbinary
  have hr := (e.chain initialLink).point_rank proof H hm
  change Input.rank _ = m at hr
  have hfit : g.binaryStart+FrontendReplay.slots binary.circuit ≤ g.roles.length := by
    have hw : g.binaryStart+FrontendReplay.slots binary.circuit ≤ m := by
      have h := hs.1
      rw [hr] at h
      exact h
    omega
  have hpubEarly := (publics_replay_eq binary hashPublic e initialLink proof H n m).trans hpublic
  obtain ⟨early,hread,hmessages⟩ := ApplicationViews.binaryView_from_late e (binaryWithBits binary bits)
    laws.binaryCapacity binaryTemplate cfg.binaryDecode cfg.binaryNonzero laws.binaryDecoder binaryFits
    cfg.binaryField cfg.fallback initialLink proof H n m hn hm hpn hnm.le hfit bd.payload hs.2.2.2.2.1
  refine ⟨early,?_,hmessages⟩
  unfold RuntimeAdaptiveViews.readBinaryView
  rw [hpubEarly]
  exact hread

end LfzkV2.Standalone.RuntimeAdaptiveReplay
