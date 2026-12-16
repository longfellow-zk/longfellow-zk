import LfzkV2.Standalone.RuntimeAdaptiveReplay

/-! The packing event of the standalone proof at its actual adaptive query
boundary (`Current.RuntimeAdaptiveAuxiliary` for one field; there is no
rescaling or conversion boundary). Only public bits already recovered from
that prefix enter the local test. -/
noncomputable section
namespace LfzkV2.Standalone.RuntimeAdaptiveAuxiliary
open LfzkV2.Current
open Standalone.ApplicationSetup Standalone.ApplicationViews Standalone.ApplicationOracle Standalone.RuntimeAdaptive
open Current.Application (FieldBackend)
open scoped Classical

variable {g : Standalone.Geometry} {F' Base Key C B Salt Oracle : Type}
variable [Field B] [Fintype B] [DecidableEq B] [Algebra (ZMod 2) B] [Fintype C]
variable {k s n t : ℕ}
variable {binary : BinaryPublic B}
variable {P : FieldBackend B k s n t}
variable {cfg : RuntimeVerifier.Public (g := g) binary P (F' := F')
  (Base := Base) (Key := Key) (C := C) (Salt := Salt)}
variable {S : RuntimeSource.Source (g := g) (F' := F') (Base := Base) (Key := Key) (C := C) binary
  (Oracle := Oracle)}
variable (laws : RuntimeSource.SamplerLaws binary P cfg S)
variable (hashPublic : Key → Option (Fin binary.nPublic → Bool))
local notation "Candidate" => WitnessSelection.Candidate B binary.Original
variable (e : Replay.Encoding g F' (RuntimeVerifier.Authentication (g := g)) Key
  (Base × ProtocolWrites.Fresh g F') C)
variable (initialLink : Digest)
variable (proof : Replay.Output g F' (RuntimeVerifier.Authentication (g := g)))
variable (H : RuntimeVerifier.Point (g := g) (F' := F') (Base := Base) (Key := Key) → Digest × C)
variable (binaryTemplate : FrontendSchedule.Plan B binary.circuit)
variable (binaryGeometry : binaryTemplate.frontend = g.binary)

include binaryTemplate binaryGeometry in
theorem packing_of_late
    (later : ℕ) (hlater : later ≤ g.roles.length)
    (bits : Fin binary.nPublic → Bool)
    (hpublic : RuntimeAdaptiveViews.publics binary hashPublic
      ((e.chain initialLink).point proof H later) = some bits)
    (bd : BinaryData (binaryWithBits binary bits) C)
    (hreadBinary : ApplicationPrefix.readBinary (binaryWithBits binary bits) cfg.packingDegree
      cfg.binaryField cfg.binaryDecode cfg.binaryNonzero cfg.fallback ((e.chain initialLink).point proof H later)
      (((e.chain initialLink).point proof H later).priorAnswers H) = some bd)
    (w : Candidate)
    (hselected : S.selected ((e.chain initialLink).point proof H
      (ApplicationPrefix.packingIndex g)) H = some w)
    (hbad : bd.frontend.source.Bad (binaryValues (binaryWithBits binary bits) w) bd.U bd.delta) :
    packingBad S (RuntimeAdaptiveViews.readPacking binary P cfg hashPublic) laws.packingDecoder
      ((e.chain initialLink).point proof H (ApplicationPrefix.packingIndex g)) H
      (H ((e.chain initialLink).point proof H (ApplicationPrefix.packingIndex g))).2 := by
  let index := ApplicationPrefix.packingIndex g
  let point := (e.chain initialLink).point proof H index
  have nontrivial : g.packingDegree ≠ 1 := ne_of_gt g.packingNontrivial
  have hindex : index < g.roles.length := by
    have hlength := g.roles_length
    simp only [index,ApplicationPrefix.packingIndex,Geometry.binaryStart,if_neg nontrivial] at *
    omega
  have hr := (e.chain initialLink).point_rank proof H hlater
  change Input.rank _ = later at hr
  have hs := ApplicationPrefix.readBinary_spec (binaryWithBits binary bits) cfg.packingDegree cfg.binaryField
    cfg.binaryDecode cfg.binaryNonzero cfg.fallback _ _ bd hreadBinary
  obtain ⟨_,⟨U,hU,hUeq⟩,⟨packing,hpacking,hdelta⟩,_,_,hdecode,hnonzero,_⟩ := hs
  have hpast : index < later := by
    by_contra h
    have hnone : ApplicationPrefix.strictAnswer
        ((e.chain initialLink).point proof H later)
        (((e.chain initialLink).point proof H later).priorAnswers H) index = none := by
      unfold ApplicationPrefix.strictAnswer
      rw [dif_neg (by rw [hr]; omega)]
    rw [hnone] at hpacking
    contradiction
  have hbinarySlots : FrontendReplay.slots binary.circuit = (g.binary.roles .binary).length := by
    have h := binaryTemplate.slots_eq_roles_length .binary
    rw [binaryGeometry] at h
    exact h
  have hwindow : g.binaryStart+FrontendReplay.slots (binaryWithBits binary bits).circuit ≤ index := by
    change g.binaryStart+FrontendReplay.slots binary.circuit ≤ index
    rw [hbinarySlots]
    rfl
  have hpacket := ApplicationViewReplay.readBinaryPacket_from_late e initialLink proof
    (binaryWithBits binary bits) cfg.fallback H index later hindex.le hlater cfg.packingDegree
    cfg.binaryField cfg.binaryDecode cfg.binaryNonzero bd hwindow hreadBinary
  have hreadU : point.readAt index (fun block => block.2.packingU) = some U :=
    (ApplicationViewReplay.readAt_replay_eq e initialLink proof H (fun block => block.2.packingU)
      index later index hindex.le hlater hindex le_rfl hpast.le).trans hU
  have hpacketPacking := ApplicationViewReplay.readPackingPacket_of_readBinaryPacket
    (binaryWithBits binary bits) cfg.fallback cfg.packingDegree cfg.binaryField cfg.binaryDecode
    cfg.binaryNonzero bd point (point.priorAnswers H) hpacket hdecode hnonzero U hreadU hUeq
  have hanswer : packing = (H point).2 :=
    Option.some.inj (hpacking.symm.trans
      (ApplicationViewReplay.strictAnswer_replay e initialLink proof H later index hlater hpast))
  have hdeltaCurrent : bd.delta = laws.packingDecoder.decode (H point).2 := by
    funext i
    rw [hdelta,laws.packing_agrees,hanswer]
  refine ⟨w,hselected,?_⟩
  have hpublicEarly := (RuntimeAdaptiveReplay.publics_replay_eq binary hashPublic
    e initialLink proof H index later).trans hpublic
  change optionBad (fun packet w answer => packet.bad w (laws.packingDecoder.decode answer))
    ((RuntimeAdaptiveViews.readPacking binary P cfg hashPublic) point (point.priorAnswers H)) w (H point).2
  unfold RuntimeAdaptiveViews.readPacking
  rw [hpublicEarly]
  simp only [Option.bind_eq_bind,Option.bind_some]
  change optionBad _ (readPackingPacket (binaryWithBits binary bits) cfg.packingDegree cfg.binaryField
    cfg.binaryDecode cfg.binaryNonzero cfg.fallback point (point.priorAnswers H)) w (H point).2
  rw [hpacketPacking]
  change bd.frontend.source.Bad (binaryValues (binaryWithBits binary bits) w) bd.U
    (laws.packingDecoder.decode (H point).2)
  rw [← hdeltaCurrent]
  exact hbad

end LfzkV2.Standalone.RuntimeAdaptiveAuxiliary
