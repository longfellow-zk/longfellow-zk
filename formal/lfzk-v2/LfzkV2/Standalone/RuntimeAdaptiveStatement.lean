import LfzkV2.Standalone.RuntimeAdaptive
import LfzkV2.Standalone.RuntimeSource

/-! The standalone adaptive prefix statement (`Current.RuntimeAdaptiveStatement`
for one field) authenticates the same early selected cells. Public values are
parsed where bound; the layout and fingerprint equations are constructed from
the fixed topology, with no execution certificate. -/
noncomputable section
namespace LfzkV2.Standalone.RuntimeAdaptiveStatement
open LfzkV2.Current
open Standalone.RuntimeAdaptive Standalone.RuntimeSource Standalone.Application Standalone.ApplicationSetup
open RecursivePolygero SumcheckV2
open Current.Application (FieldBackend FieldBackend.participant FieldBackend.indexed)
open scoped Classical

variable {g : Standalone.Geometry} {F' Base Key C B Salt : Type}
variable [Field B] [Fintype B] [DecidableEq B] [Algebra (ZMod 2) B] [Fintype C]
variable {k s n t : ℕ}
variable (binary : BinaryPublic B)
variable (P : FieldBackend B k s n t)
variable (cfg : RuntimeVerifier.Public (g := g) binary P (F' := F')
  (Base := Base) (Key := Key) (C := C) (Salt := Salt))

local notation "Point" => RuntimeVerifier.Point (g := g) (F' := F') (Base := Base) (Key := Key)
local notation "Output" => RuntimeVerifier.Output (g := g) (F' := F')
local notation "First" => RuntimeVerifier.first binary P cfg
local notation "Layout" => Fin (binary.cells+2) ↪ (Fin P.backend.nw × Fin P.backend.q)

variable (hashPublic : Key → Option (Fin binary.nPublic → Bool))

omit [Fintype C] in
theorem statementAt_spec (point : Point) (past : Fin point.rank → C)
    (data : Σ A : RuntimeVerifier.System binary (C := C), StatementData A First)
    (h : RuntimeAdaptive.statementAt binary P cfg hashPublic point past = some data) :
    RuntimeAdaptive.application binary P cfg hashPublic point past = some data.1 ∧
    ∃ layout fingerprint targets,
      StatementCompiler.addresses P binary.cells = some layout ∧
      ApplicationPrefix.strictAnswer point past 0 = some fingerprint ∧
      point.readAt g.binaryStart (fun block => block.2.fingerprints) = some targets ∧
      StatementCompiler.compile P data.1 layout cfg.countBinary
        (cfg.fingerprintBinary fingerprint)
        (cfg.binaryField targets.1,cfg.binaryField targets.2) = some data.2 := by
  simp only [RuntimeAdaptive.statementAt,Option.bind_eq_bind,Option.bind_eq_some_iff] at h
  obtain ⟨A,hA,layout,hlayout,fingerprint,hfingerprint,targets,htargets,statement,hstatement,hresult⟩ := h
  cases Option.some.inj hresult
  exact ⟨hA,layout,fingerprint,targets,hlayout,hfingerprint,htargets,hstatement⟩

omit [Fintype C] in
theorem application_layout (point : Point) (past : Fin point.rank → C)
    (A : RuntimeVerifier.System binary (C := C))
    (h : RuntimeAdaptive.application binary P cfg hashPublic point past = some A) :
    A.binaryLayout = CellLayout.selected binary.cells := by
  obtain ⟨bits,_,happlication⟩ :=
    RuntimeAdaptive.application_spec binary P cfg hashPublic point past A h
  obtain ⟨bd,_,hsetup⟩ := ApplicationPrefix.decodeChecked_spec (binaryWithBits binary bits)
    cfg.packingDegree cfg.binaryField cfg.binaryDecode cfg.binaryNonzero cfg.fallback point past A
    happlication
  exact RuntimeSource.decoded_layout (binaryWithBits binary bits) bd A hsetup

omit [Fintype C] in
theorem compiled_context
    (point : Point) (past : Fin point.rank → C) (layout : Layout)
    (A : RuntimeVerifier.System binary (C := C))
    (hA : RuntimeAdaptive.application binary P cfg hashPublic point past = some A)
    (data : StatementData A First) (fingerprint : C) (targetsB : B × B)
    (hdata : StatementCompiler.compile P A layout cfg.countBinary
      (cfg.fingerprintBinary fingerprint) targetsB = some data)
    (W : JointResponse.Oracle (First).participant)
    (coin : JointResponse.Coin (First).participant)
    (response : JointResponse.Response (First).participant)
    (cutoff : ℕ) (key : Key) :
    (Standalone.ZkJoint.authenticate data W coin response cutoff).context =
      Selection.Context.mk
        ((Counting.committedCandidates (First).backend W cutoff).image
          ((RuntimeSource.selectedParam binary P cfg layout cutoff).view key))
        (cfg.fingerprintBinary fingerprint) targetsB := by
  have hl := application_layout binary P cfg hashPublic point past A hA
  have hd := StatementCompiler.compile_fields P A layout cfg.countBinary
    (cfg.fingerprintBinary fingerprint) targetsB data hdata
  unfold Application.Authentication.context Standalone.ZkJoint.authenticate
  simp only [hd.1,hd.2.1,hd.2.2,hl]
  rfl

omit [Fintype C] in
theorem selected_of_statement (layout : Layout)
    (hlayout : StatementCompiler.addresses P binary.cells = some layout)
    (cutoff : ℕ)
    (cutOracle : (Point → Digest × C) → Key → JointResponse.Oracle (First).participant)
    (cutOff : ∀ point H H', Bcs.TotalOracle.AgreeOff point H H' →
      cutOracle H point.context = cutOracle H' point.context)
    (point : Point) (H : Point → Digest × C)
    (data : Σ A : RuntimeVerifier.System binary (C := C), StatementData A First)
    (hdata : RuntimeAdaptive.statementAt binary P cfg hashPublic point (point.priorAnswers H) = some data)
    (coin : JointResponse.Coin (First).participant)
    (response : JointResponse.Response (First).participant) :
    (RuntimeSource.source binary P cfg layout cutoff cutOracle cutOff).selected point H =
      (Standalone.ZkJoint.authenticate data.2 (cutOracle H point.context) coin response cutoff).context.extract := by
  have hs := statementAt_spec binary P cfg hashPublic point (point.priorAnswers H) data hdata
  obtain ⟨layout',fingerprint,targets,hlayout',hfingerprint,htargets,hcompile⟩ := hs.2
  have he : layout' = layout := Option.some.inj (hlayout'.symm.trans hlayout)
  subst layout'
  have hpos : 0 < point.rank := by
    unfold ApplicationPrefix.strictAnswer at hfingerprint
    split_ifs at hfingerprint with hpos
    exact hpos
  have hfp : point.priorAnswers H ⟨0,hpos⟩ = fingerprint := by
    unfold ApplicationPrefix.strictAnswer at hfingerprint
    simpa only [dif_pos hpos,Option.some.injEq] using hfingerprint
  have hresponse := RuntimeSource.fingerprintResponses_at binary P cfg point targets htargets
  have hcontext := compiled_context binary P cfg hashPublic point (point.priorAnswers H) layout data.1 hs.1
    data.2 fingerprint (cfg.binaryField targets.1,cfg.binaryField targets.2) hcompile
    (cutOracle H point.context) coin response cutoff point.context
  rw [hcontext]
  unfold RuntimeSource.source Standalone.ZkJoint.SelectedField.source
    ApplicationOracle.SelectionSource.selected Selection.atPoint
  rw [dif_pos hpos]
  simp only [hfp]
  exact congrArg (fun target : B × B =>
    (Selection.Context.mk
      ((Counting.committedCandidates (First).backend (cutOracle H point.context) cutoff).image
        ((selectedParam binary P cfg layout cutoff).view point.context))
      (cfg.fingerprintBinary fingerprint) target).extract) hresponse

omit [Fintype C] in
theorem selected_replay_same (layout : Layout) (cutoff : ℕ)
    (cutOracle : (Point → Digest × C) → Key → JointResponse.Oracle (First).participant)
    (cutOff : ∀ point H H', Bcs.TotalOracle.AgreeOff point H H' →
      cutOracle H point.context = cutOracle H' point.context)
    (e : Replay.Encoding g F' (RuntimeVerifier.Authentication (g := g)) Key
      (Base × ProtocolWrites.Fresh g F') C)
    (initialLink : Digest) (proof : Output) (H : Point → Digest × C) (n m : ℕ)
    (hn : n ≤ g.roles.length) (hm : m ≤ g.roles.length) (hpn : 0 < n) (hpm : 0 < m) :
    (RuntimeSource.source binary P cfg layout cutoff cutOracle cutOff).selected
        ((e.chain initialLink).point proof H n) H =
      (RuntimeSource.source binary P cfg layout cutoff cutOracle cutOff).selected
        ((e.chain initialLink).point proof H m) H := by
  exact Selection.atPoint_replay_same e initialLink proof H
    (RuntimeSource.source binary P cfg layout cutoff cutOracle cutOff).lists
    cfg.fingerprintBinary
    (RuntimeSource.fingerprintResponses (B := B) binary P cfg) (0,0) cutOracle n m hn hm hpn hpm

omit [Fintype C] in
/-- The global prefix reader authenticates the one early-selected candidate
on all later points. -/
theorem selected_on_replay (layout : Layout)
    (hlayout : StatementCompiler.addresses P binary.cells = some layout)
    (cutoff : ℕ)
    (cutOracle : (Point → Digest × C) → Key → JointResponse.Oracle (First).participant)
    (cutOff : ∀ point H H', Bcs.TotalOracle.AgreeOff point H H' →
      cutOracle H point.context = cutOracle H' point.context)
    (e : Replay.Encoding g F' (RuntimeVerifier.Authentication (g := g)) Key
      (Base × ProtocolWrites.Fresh g F') C)
    (initialLink : Digest) (proof : Output) (H : Point → Digest × C) (n m : ℕ)
    (hn : n ≤ g.roles.length) (hm : m ≤ g.roles.length) (hpn : 0 < n) (hpm : 0 < m)
    (data : Σ A : RuntimeVerifier.System binary (C := C), StatementData A First)
    (hdata : RuntimeAdaptive.statementAt binary P cfg hashPublic
      ((e.chain initialLink).point proof H m) (((e.chain initialLink).point proof H m).priorAnswers H) = some data)
    (coin : JointResponse.Coin (First).participant)
    (response : JointResponse.Response (First).participant) :
    (RuntimeSource.source binary P cfg layout cutoff cutOracle cutOff).selected
        ((e.chain initialLink).point proof H n) H =
      (Standalone.ZkJoint.authenticate data.2 (cutOracle H (e.context proof)) coin response cutoff).context.extract := by
  have hsame := selected_replay_same binary P cfg layout cutoff cutOracle cutOff
    e initialLink proof H n m hn hm hpn hpm
  have hselected := selected_of_statement binary P cfg hashPublic layout hlayout cutoff
    cutOracle cutOff _ H data hdata coin response
  rw [e.point_context initialLink proof H m] at hselected
  exact hsame.trans hselected

omit [Fintype C] in
theorem collision_of_statement (layout : Layout)
    (hlayout : StatementCompiler.addresses P binary.cells = some layout)
    (cutoff : ℕ)
    (cutOracle : (Point → Digest × C) → Key → JointResponse.Oracle (First).participant)
    (cutOff : ∀ point H H', Bcs.TotalOracle.AgreeOff point H H' →
      cutOracle H point.context = cutOracle H' point.context)
    (point : Point) (H : Point → Digest × C)
    (data : Σ A : RuntimeVerifier.System binary (C := C), StatementData A First)
    (hdata : RuntimeAdaptive.statementAt binary P cfg hashPublic point (point.priorAnswers H) = some data)
    (coin : JointResponse.Coin (First).participant)
    (response : JointResponse.Response (First).participant)
    (fingerprint : C)
    (hfp : ApplicationPrefix.strictAnswer point (point.priorAnswers H) 0 = some fingerprint)
    (hcollision : (Standalone.ZkJoint.authenticate data.2 (cutOracle H point.context) coin response
      cutoff).context.Collision) :
    (RuntimeSource.source binary P cfg layout cutoff cutOracle cutOff).selection point H fingerprint := by
  have hs := statementAt_spec binary P cfg hashPublic point (point.priorAnswers H) data hdata
  obtain ⟨layout',fingerprint',targets,hlayout',hfingerprint,_,hcompile⟩ := hs.2
  have he : layout' = layout := Option.some.inj (hlayout'.symm.trans hlayout)
  subst layout'
  have hf : fingerprint' = fingerprint := Option.some.inj (hfingerprint.symm.trans hfp)
  subst fingerprint'
  have hcontext := compiled_context binary P cfg hashPublic point
    (point.priorAnswers H) layout data.1 hs.1 data.2 fingerprint
    (cfg.binaryField targets.1,cfg.binaryField targets.2) hcompile
    (cutOracle H point.context) coin response cutoff point.context
  rw [RuntimeSource.selection_eq binary P cfg layout cutoff cutOracle cutOff]
  rw [hcontext] at hcollision
  exact hcollision

omit [Fintype C] in
theorem collision_on_replay (layout : Layout)
    (hlayout : StatementCompiler.addresses P binary.cells = some layout)
    (cutoff : ℕ)
    (cutOracle : (Point → Digest × C) → Key → JointResponse.Oracle (First).participant)
    (cutOff : ∀ point H H', Bcs.TotalOracle.AgreeOff point H H' →
      cutOracle H point.context = cutOracle H' point.context)
    (e : Replay.Encoding g F' (RuntimeVerifier.Authentication (g := g)) Key
      (Base × ProtocolWrites.Fresh g F') C)
    (initialLink : Digest) (proof : Output) (H : Point → Digest × C) (m : ℕ)
    (hm : m ≤ g.roles.length) (hpm : 0 < m)
    (data : Σ A : RuntimeVerifier.System binary (C := C), StatementData A First)
    (hdata : RuntimeAdaptive.statementAt binary P cfg hashPublic
      ((e.chain initialLink).point proof H m) (((e.chain initialLink).point proof H m).priorAnswers H) = some data)
    (coin : JointResponse.Coin (First).participant)
    (response : JointResponse.Response (First).participant)
    (hcollision : (Standalone.ZkJoint.authenticate data.2 (cutOracle H (e.context proof)) coin response
      cutoff).context.Collision) :
    let point := (e.chain initialLink).point proof H 0
    (RuntimeSource.source binary P cfg layout cutoff cutOracle cutOff).selection point H (H point).2 := by
  let point := (e.chain initialLink).point proof H m
  have hfp := ApplicationViewReplay.strictAnswer_replay e initialLink proof H m 0 hm hpm
  have hcol : (Standalone.ZkJoint.authenticate data.2 (cutOracle H point.context) coin response
      cutoff).context.Collision := by
    simpa only [point,e.point_context initialLink proof H m] using hcollision
  have hbad := collision_of_statement binary P cfg hashPublic layout hlayout cutoff
    cutOracle cutOff point H data hdata coin response (H ((e.chain initialLink).point proof H 0)).2 hfp hcol
  simpa only [ApplicationOracle.SelectionSource.selection,
    point,e.point_context initialLink proof H m,e.point_context initialLink proof H 0] using hbad

end LfzkV2.Standalone.RuntimeAdaptiveStatement
