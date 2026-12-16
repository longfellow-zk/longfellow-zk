import LfzkV2.Standalone.RuntimeAdaptiveReplay

/-! Actual local frontend errors of the standalone proof with adaptively
bound public bits (`Current.RuntimeAdaptiveLocal` for one field). Earlier
view success and all answer/message consistency are derived from late
parsing. -/
noncomputable section
namespace LfzkV2.Standalone.RuntimeAdaptiveLocal
open LfzkV2.Current
open Standalone.ApplicationSetup Standalone.ApplicationViews Standalone.ApplicationOracle Standalone.RuntimeAdaptive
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
local notation "Point" => RuntimeVerifier.Point (g := g) (F' := F') (Base := Base) (Key := Key)
variable (e : Replay.Encoding g F' (RuntimeVerifier.Authentication (g := g)) Key
  (Base × ProtocolWrites.Fresh g F') C)
variable (initialLink : Digest)
variable (proof : Replay.Output g F' (RuntimeVerifier.Authentication (g := g)))
variable (H : RuntimeVerifier.Point (g := g) (F' := F') (Base := Base) (Key := Key) → Digest × C)

local notation "Candidate" => WitnessSelection.Candidate B binary.Original

theorem binary_bad
    (m : ℕ) (hm : m ≤ g.roles.length)
    (bits : Fin binary.nPublic → Bool)
    (hpublic : RuntimeAdaptiveViews.publics binary hashPublic
      ((e.chain initialLink).point proof H m) = some bits)
    (bd : BinaryData (binaryWithBits binary bits) C)
    (hread : ApplicationPrefix.readBinary (binaryWithBits binary bits) cfg.packingDegree
      cfg.binaryField cfg.binaryDecode cfg.binaryNonzero cfg.fallback ((e.chain initialLink).point proof H m)
      (((e.chain initialLink).point proof H m).priorAnswers H) = some bd)
    (query : ℕ) (hquery : query < FrontendReplay.slots binary.circuit) (w : Candidate)
    (hselected : S.selected ((e.chain initialLink).point proof H (g.binaryStart+query)) H = some w)
    (hbad : FrontendReplay.BadAt bd.decode bd.nonzero binary.circuit (binaryWithBits binary bits).padPlan
      bd.payload bd.answers
      (ApplicationViews.inputs (binaryWithBits binary bits) (binaryValues (binaryWithBits binary bits) w))
      (fun i => binaryValues (binaryWithBits binary bits) w
        (CellLayout.Binary.pad binary.words binary.degree binary.pads i)) query) :
    frontendBad S (RuntimeAdaptiveViews.readBinaryView binary P cfg S laws hashPublic binaryTemplate binaryFits)
      ((e.chain initialLink).point proof H (g.binaryStart+query)) H
      (H ((e.chain initialLink).point proof H (g.binaryStart+query))).2 := by
  let current := g.binaryStart+query
  let currentBinary := binaryWithBits binary bits
  have hs := ApplicationPrefix.readBinary_spec currentBinary cfg.packingDegree cfg.binaryField
    cfg.binaryDecode cfg.binaryNonzero cfg.fallback _ _ bd hread
  have hr := (e.chain initialLink).point_rank proof H hm
  change Input.rank _ = m at hr
  have hwindow : g.binaryStart+FrontendReplay.slots binary.circuit ≤ m := by
    have h := hs.1
    rw [hr] at h
    exact h
  have hcm : current < m := by dsimp only [current]; omega
  have hc : current ≤ g.roles.length := by omega
  have hstart : g.binaryStart ≤ current := by dsimp only [current]; omega
  obtain ⟨early,hearly,hmessages⟩ := RuntimeAdaptiveReplay.binaryRead_from_late binary P cfg S laws
    hashPublic binaryTemplate binaryFits e initialLink proof H
    current m hc hm hstart hcm bits hpublic bd hread
  let view : FrontendView B binary.Pad Candidate Point C := binaryViewOfPayload currentBinary
    binaryTemplate laws.binaryCapacity cfg.binaryDecode cfg.binaryNonzero laws.binaryDecoder
    binaryFits cfg.fallback early
  have hcurrent := (e.chain initialLink).point_rank proof H hc
  change Input.rank _ = current at hcurrent
  have hindex : ((e.chain initialLink).point proof H current).rank-g.binaryStart = query := by
    rw [hcurrent]; dsimp only [current]; omega
  apply frontendBad_of_prefix S _ _ H _ view hearly w bd.payload bd.answers
  · change g.binaryStart ≤ _; rwa [hcurrent]
  · exact hselected
  · intro j hj
    change j ≤ ((e.chain initialLink).point proof H current).rank-g.binaryStart at hj
    rw [hcurrent] at hj
    rw [hs.2.2.2.2.2.2.2]
    exact frontendTape_eq_answersWith e initialLink proof H current m g.binaryStart
      (FrontendReplay.slots binary.circuit) hc hm hstart hcm (by dsimp only [current]; omega) cfg.fallback j hj
  · intro role hrole
    change FrontendReplay.queryIndex binary.circuit role 0 ≤
      ((e.chain initialLink).point proof H current).rank-g.binaryStart at hrole
    rw [hcurrent] at hrole
    exact (hmessages role hrole).symm
  · change FrontendReplay.BadAt cfg.binaryDecode cfg.binaryNonzero binary.circuit currentBinary.padPlan
      bd.payload bd.answers (ApplicationViews.inputs currentBinary (binaryValues currentBinary w))
      (fun i => binaryValues currentBinary w (CellLayout.Binary.pad binary.words binary.degree binary.pads i))
      (((e.chain initialLink).point proof H current).rank-g.binaryStart)
    rw [hindex]
    simpa only [hs.2.2.2.2.2.1,hs.2.2.2.2.2.2.1] using hbad

end LfzkV2.Standalone.RuntimeAdaptiveLocal
