import LfzkV2.Standalone.Soundness.RuntimeCharges
import LfzkV2.Standalone.RuntimeAdaptiveAccepted

/-! Shared adaptive Fiat–Shamir reduction from actual runtime acceptance.
The leading query budget is that of the original prover, across every
request branch, rather than a sum of fixed-public experiments. -/
noncomputable section
namespace LfzkV2.Standalone.Soundness.RuntimeCharges
open LfzkV2.Current
open Current.Application (FieldBackend FieldBackend.participant FieldBackend.indexed)
open Standalone.Application Standalone.ApplicationSetup Standalone.ApplicationOracle RecursivePolygero ProfileAnalysis Finset
open Merkle.RandomOracle
open scoped Classical

variable {g : Standalone.Geometry} {F' : Type} {Base Key C B Salt Enc Request : Type}
variable [Field B] [Fintype B] [DecidableEq B] [Algebra (ZMod 2) B] [Fintype C]
variable {k s n t : ℕ}
variable (binary : BinaryPublic B)
variable (P : FieldBackend B k s n t)
variable (cfg : RuntimeVerifier.Public (g := g) binary P (F' := F')
  (Base := Base) (Key := Key) (C := C) (Salt := Salt))
local notation "Pair" => Selection.Pair B binary.Original
local notation "Point" => RuntimeVerifier.Point (g := g) (F' := F')
  (Base := Base) (Key := Key)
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
variable (cutOracle : (RuntimeVerifier.Point (g := g) (F' := F')
  (Base := Base) (Key := Key) → Digest × C) → Key → JointResponse.Oracle
    (RuntimeVerifier.first binary P cfg).participant)
variable (cutOff : ∀ point H H', Bcs.TotalOracle.AgreeOff point H H' →
  cutOracle H point.context = cutOracle H' point.context)
local notation "S" => RuntimeSource.source binary P cfg layout cutoff cutOracle cutOff
variable (laws : RuntimeSource.SamplerLaws binary P cfg
  (RuntimeSource.source binary P cfg layout cutoff cutOracle cutOff))
variable (binaryTemplate : FrontendSchedule.Plan B binary.circuit)
variable (binaryFits : binaryTemplate.capacity ≤ laws.binaryCapacity)
local notation "readers" => RuntimeAdaptiveCharges.concreteReaders S laws hashPublic
  binaryTemplate binaryFits

variable (draw : C → RuntimeVerifier.RawSamples binary P cfg)
variable [Inhabited (RuntimeVerifier.Family binary P cfg).Leaf]

variable (hlayout : StatementCompiler.addresses P binary.cells = some layout)
variable (binaryGeometry : binaryTemplate.frontend = g.binary)

include hlayout binaryGeometry in
/-- The algebraic cover uses the decoded application and the explained
joint opening, independently of the transcript's final-seal construction.
It reconstructs the common selected witness from the actual prefix. The
transcript realization must separately supply query membership and order. -/
theorem decoded_charge_cover (epsilon : ℚ) (output : Output) (H : Point → Digest × C)
    (decoded : Decoded)
    (hd : RuntimeAdaptiveVerifier.decode binary P cfg earlier hashPublic draw output H = some decoded)
    (hverify : let auth := RuntimeAdaptiveBackend.authentication binary P cfg earlier cutOracle cutoff output H decoded
      JointResponse.Verify (First).participant auth.statement auth.oracle auth.coin auth.response decoded.query)
    (hfailure : ¬ ∃ w, (RuntimeAdaptiveBackend.authentication binary P cfg earlier cutOracle cutoff output H decoded).recover =
      some w ∧ decoded.application.True w) :
    let charge := single laws readers (RuntimeVerifier.encodeResponses binary P cfg)
      (RuntimeAdaptiveBackend.derive binary P cfg hashPublic)
      (RuntimeVerifier.batchingDecoder binary P cfg draw)
      (RuntimeVerifier.queryDecoder binary P cfg) cutoff epsilon
    let pairCharge := pair («S» := S) (RuntimeAdaptiveBackend.derive binary P cfg hashPublic)
      (RuntimeVerifier.batchingDecoder binary P cfg draw)
      (RuntimeVerifier.queryDecoder binary P cfg) epsilon
    (∃ i < g.roles.length, 1 ≤ charge ((M).point output H i) H (H ((M).point output H i))) ∨
      (∃ i < g.roles.length, ∃ parent response,
        parent.point = (M).point output H i ∧
        parent.child g.batchingIndex_next (RuntimeVerifier.encodeResponses binary P cfg) response = (M).point output H (i+1) ∧
        1 ≤ pairCharge parent response H (H parent.point)
          (H (parent.child g.batchingIndex_next (RuntimeVerifier.encodeResponses binary P cfg) response))) := by
    have hcover := RuntimeAdaptiveAccepted.decoded_failure_cover binary P cfg earlier hashPublic layout
      cutoff cutOracle cutOff laws binaryTemplate binaryFits hlayout binaryGeometry
      draw output H decoded hd hfailure
    rcases hcover with hbackend | ⟨index,hindex,hcharged⟩
    · have hb := RuntimeAdaptiveBackend.failure_charged binary P cfg earlier hashPublic draw cutOracle cutoff epsilon
        output H decoded hd hverify hbackend
      let e := encodings output.request
      let parent := BackendPath.parent e cfg.initialLink output.proof H g.batchingIndex
      let response := ((H parent.point).1,RuntimeVerifier.responses binary P cfg output.proof)
      have hp : parent.point = (M).point output H g.batchingIndex.val := by
        rw [RuntimeAdaptiveVerifier.point_eq]
        exact BackendPath.parent_point e cfg.initialLink output.proof H g.batchingIndex
      have ho := RuntimeAdaptiveBackend.opening_eq binary P cfg earlier output H
      rcases hb with hb | hb | hb
      · refine Or.inl ⟨g.batchingIndex.val,g.batchingIndex.isLt,?_⟩
        rw [← hp]
        apply backend_charged laws readers _ _ _ _ cutoff epsilon
        simpa only [BackendOracle.single_point,RuntimeSource.source,Standalone.ZkJoint.SelectedField.source] using hb
      · refine Or.inl ⟨g.openingIndex.val,g.openingIndex.isLt,?_⟩
        apply backend_charged laws readers _ _ _ _ cutoff epsilon
        rw [ho,BackendOracle.single_child (First).participant
          g.batchingIndex_next (RuntimeVerifier.encodeResponses binary P cfg)
          (RuntimeVerifier.encodeResponses_injective binary P cfg)]
        rw [ho] at hb
        simpa only [RuntimeSource.source,Standalone.ZkJoint.SelectedField.source] using hb
      · refine Or.inr ⟨g.batchingIndex.val,g.batchingIndex.isLt,parent,response,hp,?_,?_⟩
        · rw [← ho,g.openingIndex_val]
        · change 1 ≤ BackendFS.high (First).participant _ _ _ _ _ _ _ _ _ _
          rw [← ho]
          exact hb
    · exact Or.inl ⟨index,hindex,application_charged laws readers _ _ _ _ cutoff epsilon _ H _ hcharged⟩

end LfzkV2.Standalone.Soundness.RuntimeCharges
