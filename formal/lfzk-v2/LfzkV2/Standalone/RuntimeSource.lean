import LfzkV2.Standalone.RuntimeVerifier
import LfzkV2.Standalone.ApplicationViews
import LfzkV2.Standalone.StatementCompiler

/-! The standalone runtime's selected witness source, sampler laws and
decoded affine statement (`Current.RuntimeSource` for one field). The layout
and selected parameter are reconstructed from the actual decoded application. -/
noncomputable section
namespace LfzkV2.Standalone.RuntimeSource
open LfzkV2.Current Standalone.ApplicationSetup Standalone.ApplicationOracle RecursivePolygero SumcheckV2
open Current.Application (FieldBackend FieldBackend.participant FieldBackend.indexed)
open scoped Classical

variable {g : Standalone.Geometry} {F' Base Key C B Salt : Type}
variable [Field B] [Fintype B] [DecidableEq B] [Algebra (ZMod 2) B] [Fintype C]
variable {k s n t : ℕ}
variable (binary : BinaryPublic B)
variable (P : FieldBackend B k s n t)
variable (cfg : RuntimeVerifier.Public (g := g) binary P (F' := F') (Base := Base) (Key := Key) (C := C) (Salt := Salt))

local notation "Point" => RuntimeVerifier.Point (g := g) (F' := F') (Base := Base) (Key := Key)
local notation "First" => RuntimeVerifier.first binary P cfg

section Queries
variable {Oracle : Type}

abbrev Source := SelectionSource g.roles Key
  (RuntimeVerifier.Block (g := g) (F' := F') (Base := Base))
  Digest (Body g F' (RuntimeVerifier.Authentication (g := g))) C Oracle B binary.Original

/-- Ideal sampling laws at the actual runtime boundaries. Every dimension is
fixed by public circuit and layout data. -/
structure SamplerLaws (S : Source (g := g) (F' := F') (Base := Base) (Key := Key) (C := C) binary (Oracle := Oracle)) where
  binaryCapacity : ℕ
  binaryDecoder : FrontendReplay.Decoder binaryCapacity cfg.binaryDecode cfg.binaryNonzero
  packingDecoder : BalancedDecoder C (Fin binary.degree → B)
  packing_agrees : ∀ answer i, packingDecoder.decode answer i = cfg.binaryDecode answer i.val
  selectionDecoder : BalancedDecoder C (WitnessSelection.Coins B binary.Original)
  selection_agrees : ∀ answer, selectionDecoder.decode answer = S.coins answer

end Queries

section CanonicalSelection

/-- Read the fingerprint responses from the actual current block; the
selection wrapper restricts this reader to the bound rank-one prefix. -/
def fingerprintResponses (point : Point) : B × B :=
  (((point.block).bind fun block => block.2.fingerprints).map fun targets =>
    (cfg.binaryField targets.1,cfg.binaryField targets.2)).getD (0,0)

/-- The selected view uses exactly the canonical full-cell map used by the
late statement compiler. -/
def selectedParam (layout : Fin (binary.cells+2) ↪ (Fin P.backend.nw × Fin P.backend.q))
    (cutoff : ℕ) : Current.ZkJoint.SelectedField (First).participant binary.Original Key :=
  StatementCompiler.selected P layout cfg.countBinary cutoff (CellLayout.selected binary.cells)

def source (layout : Fin (binary.cells+2) ↪ (Fin P.backend.nw × Fin P.backend.q)) (cutoff : ℕ)
    (cutOracle : (Point → Digest × C) → Key → JointResponse.Oracle (First).participant)
    (cutOff : ∀ point H H', Bcs.TotalOracle.AgreeOff point H H' →
      cutOracle H point.context = cutOracle H' point.context) :
    Source (g := g) (F' := F') (Base := Base) (Key := Key) (C := C)
      binary (Oracle := JointResponse.Oracle (First).participant) :=
  Standalone.ZkJoint.SelectedField.source (selectedParam binary P cfg layout cutoff)
    cfg.fingerprintBinary (fingerprintResponses (B := B) binary P cfg) (0,0) cutOracle cutOff

omit [Fintype C] in
/-- Successful application reconstruction fixes the public cell map. -/
theorem decoded_layout (bd : BinaryData binary C) (A : RuntimeVerifier.System binary (C := C))
    (h : ApplicationSetup.decode binary bd = some A) :
    A.binaryLayout = CellLayout.selected binary.cells := by
  unfold ApplicationSetup.decode at h
  split at h
  · cases Option.some.inj h
    rfl
  · contradiction

omit [Fintype C] [DecidableEq B] in
/-- The response reader is exactly the pair already bound at rank one. -/
theorem fingerprintResponses_at (point : Point) (targets : F' × F')
    (h : point.readAt g.binaryStart (fun block => block.2.fingerprints) = some targets) :
    Selection.responsesAt (fingerprintResponses (B := B) binary P cfg) (0,0) point =
      (cfg.binaryField targets.1,cfg.binaryField targets.2) := by
  unfold Input.readAt at h
  change ((point.atRank 1).bind Input.block).bind (fun block => block.2.fingerprints) = some targets at h
  unfold Selection.responsesAt
  cases hp : point.atRank 1 with
  | none => simp only [hp,Option.bind_none] at h; contradiction
  | some previous =>
      cases hb : previous.block with
      | none => simp only [hp,hb,Option.bind_some,Option.bind_none] at h; contradiction
      | some block =>
          simp only [hp,hb,Option.bind_some] at h
          simp only [Option.map_some,Option.getD_some,fingerprintResponses,hb,Option.bind_some,h,
            Option.map_some,Option.getD_some]

omit [Fintype C] in
/-- Compiling the authenticated rows preserves exactly the early selection
context: the physical full-cell projection and the response. -/
theorem compiled_context (layout : Fin (binary.cells+2) ↪ (Fin P.backend.nw × Fin P.backend.q))
    (bd : BinaryData binary C) (A : RuntimeVerifier.System binary (C := C))
    (hA : ApplicationSetup.decode binary bd = some A)
    (data : Application.StatementData A First) (fingerprint : C) (targetsB : B × B)
    (hdata : StatementCompiler.compile P A layout cfg.countBinary
      (cfg.fingerprintBinary fingerprint) targetsB = some data)
    (W : JointResponse.Oracle (First).participant)
    (coin : JointResponse.Coin (First).participant)
    (response : JointResponse.Response (First).participant)
    (cutoff : ℕ) (key : Key) :
    (Standalone.ZkJoint.authenticate data W coin response cutoff).context =
      Selection.Context.mk
        ((RecursivePolygero.Counting.committedCandidates (First).backend W cutoff).image
          ((selectedParam binary P cfg layout cutoff).view key))
        (cfg.fingerprintBinary fingerprint) targetsB := by
  have hl := decoded_layout binary bd A hA
  have hd := StatementCompiler.compile_fields P A layout cfg.countBinary
    (cfg.fingerprintBinary fingerprint) targetsB data hdata
  unfold Application.Authentication.context Standalone.ZkJoint.authenticate
  simp only [hd.1,hd.2.1,hd.2.2,hl]
  rfl

omit [Fintype C] in
theorem selection_eq (layout : Fin (binary.cells+2) ↪ (Fin P.backend.nw × Fin P.backend.q))
    (cutoff : ℕ)
    (cutOracle : (Point → Digest × C) → Key → JointResponse.Oracle (First).participant)
    (cutOff : ∀ point H H', Bcs.TotalOracle.AgreeOff point H H' →
      cutOracle H point.context = cutOracle H' point.context)
    (point : Point) (H : Point → Digest × C) (answer : C) :
    (source binary P cfg layout cutoff cutOracle cutOff).selection point H answer ↔
      cfg.fingerprintBinary answer ∈ WitnessSelection.badCoins
        ((Counting.committedCandidates (First).backend (cutOracle H point.context) cutoff).image
          ((selectedParam binary P cfg layout cutoff).view point.context)) := by
  simp only [SelectionSource.selection,source,Standalone.ZkJoint.SelectedField.source,
    selectedParam,StatementCompiler.selected,WitnessSelection.badCoins,Finset.mem_filter,
    Finset.mem_univ,true_and]
  constructor
  · intro h
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩
  · intro h
    exact (Finset.mem_filter.mp h).2

end CanonicalSelection
end LfzkV2.Standalone.RuntimeSource
