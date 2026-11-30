import LfzkV2.Standalone.RuntimeAdaptiveStatement
import LfzkV2.Standalone.RuntimeAdaptiveRoles
import LfzkV2.Standalone.RuntimeAdaptiveLocal
import LfzkV2.Standalone.RuntimeAdaptiveAuxiliary
import LfzkV2.Standalone.RuntimeAdaptiveBackend

/-! The causal failure cover of the standalone proof for adaptive requests
(`Current.RuntimeAdaptiveAccepted` for one field). The public bits are read
from the actual prefix where they are bound; all local charges belong to one
query space and the same early-selected private candidate. -/
noncomputable section
namespace LfzkV2.Standalone.RuntimeAdaptiveAccepted
open LfzkV2.Current
open Standalone.RuntimeAdaptive Standalone.RuntimeSource Standalone.ApplicationViews Standalone.ApplicationOracle
open Standalone.Application Standalone.ApplicationSetup RecursivePolygero SumcheckV2
open Current.Application (FieldBackend)
open scoped Classical

private theorem indicator_charged {event : Prop} (h : event) : 1 ≤ indicator event := by
  simp only [indicator,if_pos h,le_refl]

variable {g : Standalone.Geometry} {F' Base Key C B Salt Request : Type}
variable [Field B] [Fintype B] [DecidableEq B] [Algebra (ZMod 2) B] [Fintype C]
variable {k s n t : ℕ}
variable (binary : BinaryPublic B)
variable (P : FieldBackend B k s n t)
variable (cfg : RuntimeVerifier.Public (g := g) binary P (F' := F')
  (Base := Base) (Key := Key) (C := C) (Salt := Salt))
local notation "Candidate" => WitnessSelection.Candidate B binary.Original
local notation "Point" => RuntimeVerifier.Point (g := g) (F' := F') (Base := Base) (Key := Key)
local notation "Decoded" => RuntimeVerifier.Decoded binary P cfg
local notation "First" => RuntimeVerifier.first binary P cfg
variable (earlier : Request → Replay.Encoding g F' (RuntimeVerifier.Authentication (g := g)) Key
  (RuntimeVerifier.Block (g := g) (F' := F') (Base := Base)) C)
local notation "encodings" => RuntimeAdaptiveVerifier.encodings binary P cfg earlier
local notation "M" => RuntimeAdaptiveVerifier.chain binary P cfg earlier
local notation "Output" => RuntimeAdaptiveVerifier.Output (g := g) (F' := F') (Request := Request)
variable (hashPublic : Key → Option (Fin binary.nPublic → Bool))
variable (layout : Fin (binary.cells+2) ↪ (Fin P.backend.nw × Fin P.backend.q))
variable (cutoff : ℕ)
variable (cutOracle : (RuntimeVerifier.Point (g := g) (F' := F') (Base := Base) (Key := Key) → Digest × C) →
  Key → JointResponse.Oracle (RuntimeVerifier.first binary P cfg).participant)
variable (cutOff : ∀ point H H', Bcs.TotalOracle.AgreeOff point H H' →
  cutOracle H point.context = cutOracle H' point.context)
local notation "S" => RuntimeSource.source binary P cfg layout cutoff cutOracle cutOff
variable (laws : RuntimeSource.SamplerLaws binary P cfg
  (RuntimeSource.source binary P cfg layout cutoff cutOracle cutOff))
variable (binaryTemplate : FrontendSchedule.Plan B binary.circuit)
variable (binaryFits : binaryTemplate.capacity ≤ laws.binaryCapacity)
local notation "readers" => RuntimeAdaptiveCharges.concreteReaders S laws hashPublic binaryTemplate binaryFits

def Charged (output : Output) (H : Point → Digest × C) : Prop :=
  ∃ index < g.roles.length,
    1 ≤ RuntimeAdaptiveCharges.single S laws readers ((M).point output H index) H
      (H ((M).point output H index))

section Parsed
variable (bits : Fin binary.nPublic → Bool)
local notation "currentBinary" => binaryWithBits binary bits

/-- The two actual parsed algebraic events. -/
def ParsedBad (bd : BinaryData currentBinary C) (w : Candidate) : Prop :=
  (∃ query < FrontendReplay.slots binary.circuit,
    FrontendReplay.BadAt bd.decode bd.nonzero binary.circuit (currentBinary).padPlan bd.payload bd.answers
      (ApplicationViews.inputs currentBinary (binaryValues currentBinary w))
      (fun i => binaryValues currentBinary w (CellLayout.Binary.pad binary.words binary.degree binary.pads i)) query) ∨
  bd.frontend.source.Bad (binaryValues currentBinary w) bd.U bd.delta

omit [Fintype C] in
theorem parsedBad_iff (bd : BinaryData currentBinary C)
    (A : RuntimeVerifier.System binary (C := C))
    (h : ApplicationSetup.decode currentBinary bd = some A)
    (w : Candidate) : A.Bad w ↔ ParsedBad binary bits bd w := by
  unfold ApplicationSetup.decode at h
  split at h
  · cases Option.some.inj h
    rfl
  · contradiction
end Parsed

omit [Fintype C] in
private theorem batching_pos : 0 < g.batchingIndex.val := by
  have h := g.batchingIndex_add_two
  have hl := g.roles_length
  omega

theorem parsed_charged
    (hlayout : StatementCompiler.addresses P binary.cells = some layout)
    (binaryGeometry : binaryTemplate.frontend = g.binary)
    (output : Output) (H : Point → Digest × C) (decoded : Decoded)
    (hstatement : RuntimeAdaptive.statementAt binary P cfg hashPublic
      (((encodings output.request).chain cfg.initialLink).point output.proof H g.batchingIndex.val)
      ((((encodings output.request).chain cfg.initialLink).point output.proof H g.batchingIndex.val).priorAnswers H) =
      some ⟨decoded.application,decoded.statement⟩)
    (bits : Fin binary.nPublic → Bool)
    (hpublic : RuntimeAdaptiveViews.publics binary hashPublic
      (((encodings output.request).chain cfg.initialLink).point output.proof H g.batchingIndex.val) = some bits)
    (bd : BinaryData (binaryWithBits binary bits) C)
    (hbinary : ApplicationPrefix.readBinary (binaryWithBits binary bits) cfg.packingDegree cfg.binaryField
      cfg.binaryDecode cfg.binaryNonzero cfg.fallback
      (((encodings output.request).chain cfg.initialLink).point output.proof H g.batchingIndex.val)
      ((((encodings output.request).chain cfg.initialLink).point output.proof H g.batchingIndex.val).priorAnswers H) = some bd)
    (w : Candidate)
    (hselected : (RuntimeAdaptiveBackend.authentication binary P cfg earlier cutOracle cutoff output H decoded).context.extract = some w)
    (hbad : ParsedBad binary bits bd w) :
    Charged binary P cfg earlier hashPublic layout cutoff cutOracle cutOff laws binaryTemplate binaryFits output H := by
  let e := encodings output.request
  have selected (index : ℕ) (hi : index < g.roles.length) (hpos : 0 < index) :
      (S).selected ((e.chain cfg.initialLink).point output.proof H index) H = some w :=
    (RuntimeAdaptiveStatement.selected_on_replay binary P cfg hashPublic layout hlayout cutoff cutOracle cutOff
      e cfg.initialLink output.proof H index g.batchingIndex.val hi.le g.batchingIndex.isLt.le hpos
      (batching_pos (g := g))
      ⟨decoded.application,decoded.statement⟩ hstatement decoded.coin
      (RuntimeVerifier.responses binary P cfg output.proof)).trans hselected
  have binaryWindow : FrontendReplay.slots binary.circuit = (g.binary.roles .binary).length := by
    have hh := binaryTemplate.slots_eq_roles_length .binary
    rwa [binaryGeometry] at hh
  have nontrivial : g.packingDegree ≠ 1 := ne_of_gt g.packingNontrivial
  have hp : ApplicationPrefix.packingIndex g < g.roles.length := by
    have hh := g.roles_length
    simp only [ApplicationPrefix.packingIndex,Geometry.binaryStart,if_neg nontrivial] at *; omega
  rcases hbad with ⟨query,hquery,hbad⟩ | hbad
  · have hi : g.binaryStart+query < g.roles.length := by
      have hh := g.roles_length; have hqq := hquery
      rw [binaryWindow] at hqq; dsimp only [Geometry.binaryStart]; omega
    have hlocal := RuntimeAdaptiveLocal.binary_bad binary P cfg S laws hashPublic
      binaryTemplate binaryFits e cfg.initialLink output.proof H g.batchingIndex.val g.batchingIndex.isLt.le
      bits hpublic bd hbinary query hquery w (selected _ hi (by have := g.binaryStart_pos; omega)) hbad
    refine ⟨g.binaryStart+query,hi,?_⟩
    rw [RuntimeAdaptiveVerifier.point_eq]
    rw [RuntimeAdaptiveRoles.binary_single binary P cfg S laws binaryTemplate e cfg.initialLink output.proof H readers
      binaryGeometry query hquery]
    exact indicator_charged hlocal
  · have hlocal := RuntimeAdaptiveAuxiliary.packing_of_late laws hashPublic e cfg.initialLink
      output.proof H binaryTemplate binaryGeometry g.batchingIndex.val g.batchingIndex.isLt.le bits hpublic bd hbinary
      w (selected _ hp (by dsimp only [ApplicationPrefix.packingIndex,Geometry.binaryStart]; omega)) hbad
    refine ⟨ApplicationPrefix.packingIndex g,hp,?_⟩
    rw [RuntimeAdaptiveVerifier.point_eq,
      RuntimeAdaptiveRoles.packing_single binary P cfg S laws e cfg.initialLink output.proof H readers]
    exact indicator_charged hlocal

variable [Inhabited (RuntimeVerifier.Family binary P cfg).Leaf]

/-- Actual decoding supplies all late data and the recovered candidate. Each
failure is then charged at its real earlier boundary, including selection
collisions at the first fingerprint query. -/
theorem decoded_failure_cover
    (hlayout : StatementCompiler.addresses P binary.cells = some layout)
    (binaryGeometry : binaryTemplate.frontend = g.binary)
    (draw : C → RuntimeVerifier.RawSamples binary P cfg)
    (output : Output) (H : Point → Digest × C) (decoded : Decoded)
    (hd : RuntimeAdaptiveVerifier.decode binary P cfg earlier hashPublic draw output H = some decoded)
    (hfailure : ¬ ∃ w,
      (RuntimeAdaptiveBackend.authentication binary P cfg earlier cutOracle cutoff output H decoded).recover = some w ∧
        decoded.application.True w) :
    RuntimeAdaptiveBackend.Bad binary P cfg earlier cutOracle cutoff output H decoded ∨
      Charged binary P cfg earlier hashPublic layout cutoff cutOracle cutOff laws binaryTemplate binaryFits output H := by
  let e := encodings output.request
  let auth := RuntimeAdaptiveBackend.authentication binary P cfg earlier cutOracle cutoff output H decoded
  have hs := (RuntimeAdaptiveVerifier.decode_spec binary P cfg earlier hashPublic draw output H decoded hd).1
  rw [BackendPath.parent_point] at hs
  rcases auth.extraction_failure_cover hfailure with hbackend | ⟨w,hselected,hbad⟩
  · rcases (RuntimeAdaptiveBackend.bad_or_collision binary P cfg earlier cutOracle cutoff output H decoded).mp hbackend
      with hbad | hcollision
    · exact Or.inl hbad
    · have hc := RuntimeAdaptiveStatement.collision_on_replay binary P cfg hashPublic layout hlayout cutoff cutOracle cutOff
        e cfg.initialLink output.proof H g.batchingIndex.val g.batchingIndex.isLt.le (batching_pos (g := g))
        ⟨decoded.application,decoded.statement⟩ hs decoded.coin (RuntimeVerifier.responses binary P cfg output.proof) hcollision
      refine Or.inr ⟨0,by rw [g.roles_length]; omega,?_⟩
      rw [RuntimeAdaptiveVerifier.point_eq,
        RuntimeAdaptiveRoles.fingerprint_single binary P cfg S laws e cfg.initialLink output.proof H readers]
      exact indicator_charged hc
  · have hA := (RuntimeAdaptiveStatement.statementAt_spec binary P cfg hashPublic _ _ _ hs).1
    obtain ⟨bits,hbits,happlication⟩ :=
      RuntimeAdaptive.application_spec binary P cfg hashPublic _ _ _ hA
    obtain ⟨bd,hbinary,hsetup⟩ := ApplicationPrefix.decodeChecked_spec (binaryWithBits binary bits)
      cfg.packingDegree cfg.binaryField cfg.binaryDecode cfg.binaryNonzero cfg.fallback _ _ _ happlication
    have hpublic : RuntimeAdaptiveViews.publics binary hashPublic
        ((e.chain cfg.initialLink).point output.proof H g.batchingIndex.val) = some bits := hbits
    exact Or.inr (parsed_charged binary P cfg earlier hashPublic layout cutoff cutOracle cutOff laws
      binaryTemplate binaryFits hlayout binaryGeometry output H decoded hs bits hpublic
      bd hbinary w hselected ((parsedBad_iff binary bits bd decoded.application hsetup w).mp hbad))

end LfzkV2.Standalone.RuntimeAdaptiveAccepted
