import LfzkV2.Standalone.RuntimeAdaptiveVerifier
import LfzkV2.Standalone.RuntimeVerifier
import LfzkV2.Standalone.BackendOracle

/-! Joint-backend charging on the one adaptive runtime path. The affine
statement comes from the bound prefix, while the opening retains both actual
responses and the batching answer's link. -/
noncomputable section
namespace LfzkV2.Standalone.RuntimeAdaptiveBackend
open LfzkV2.Current
open Current.Application (FieldBackend FieldBackend.participant FieldBackend.indexed)
open Standalone.Application Standalone.ApplicationSetup Standalone.ApplicationOracle RecursivePolygero SumcheckV2
open scoped Classical

variable {g : Standalone.Geometry} {F' : Type} {Base Key C B Salt Request : Type}
variable [Field B] [Fintype B] [DecidableEq B] [Algebra (ZMod 2) B] [Fintype C]
variable {k s n t : ℕ}
variable (binary : BinaryPublic B)
variable (P : FieldBackend B k s n t)
variable (cfg : RuntimeVerifier.Public (g := g) binary P (F' := F')
  (Base := Base) (Key := Key) (C := C) (Salt := Salt))
local notation "Point" => RuntimeVerifier.Point (g := g) (F' := F')
  (Base := Base) (Key := Key)
local notation "First" => RuntimeVerifier.first binary P cfg
local notation "Decoded" => RuntimeVerifier.Decoded binary P cfg
local notation "Output" => RuntimeAdaptiveVerifier.Output (g := g) (F' := F') (Request := Request)
local notation "Parent" => BackendQueries.Parent g.roles Key
  (RuntimeVerifier.Block (g := g) (F' := F') (Base := Base)) Digest g.batchingIndex
variable (earlier : Request → Replay.Encoding g F' (RuntimeVerifier.Authentication (g := g)) Key
  (RuntimeVerifier.Block (g := g) (F' := F') (Base := Base)) C)
local notation "encodings" => RuntimeAdaptiveVerifier.encodings binary P cfg earlier
local notation "M" => RuntimeAdaptiveVerifier.chain binary P cfg earlier
variable (hashPublic : Key → Option (Fin binary.nPublic → Bool))

def derive (parent : Parent) (past : Fin g.batchingIndex.val → C) :
    JointResponse.Statement (First).participant :=
  ((RuntimeAdaptive.statementAt binary P cfg hashPublic parent.point past).map
    (fun data => data.2.statement)).getD (RuntimeVerifier.zeroStatement binary P cfg)

variable (draw : C → RuntimeVerifier.RawSamples binary P cfg)
variable (cutOracle : (RuntimeVerifier.Point (g := g) (F' := F')
  (Base := Base) (Key := Key) → Digest × C) → Key → JointResponse.Oracle
    (RuntimeVerifier.first binary P cfg).participant)
variable (cutoff : ℕ) (epsilon : ℚ)

def authentication (output : Output) (H : Point → Digest × C) (decoded : Decoded) :=
  ZkJoint.authenticate decoded.statement
    (cutOracle H ((encodings output.request).context output.proof)) decoded.coin
    (RuntimeVerifier.responses binary P cfg output.proof) cutoff

def Bad (output : Output) (H : Point → Digest × C) (decoded : Decoded) : Prop :=
  let a := authentication binary P cfg earlier cutOracle cutoff output H decoded
  JointResponse.failure (First).participant a.statement a.oracle a.coin a.response ∨
    NonrecursiveFS.decodedOutsideList (First).backend a.statement a.oracle a.coin a.response cutoff

omit [Fintype C] in
theorem bad_or_collision (output : Output) (H : Point → Digest × C) (decoded : Decoded) :
    (authentication binary P cfg earlier cutOracle cutoff output H decoded).BackendBad ↔
      Bad binary P cfg earlier cutOracle cutoff output H decoded ∨
        (authentication binary P cfg earlier cutOracle cutoff output H decoded).context.Collision := by
  simp only [Standalone.Application.Authentication.BackendBad,Bad]
  tauto

variable [Inhabited (RuntimeVerifier.Family binary P cfg).Leaf]

omit [Fintype C] in
theorem decoded_statement (output : Output) (H : Point → Digest × C) (decoded : Decoded)
    (hd : RuntimeAdaptiveVerifier.decode binary P cfg earlier hashPublic draw output H = some decoded) :
    (BackendPath.parent (encodings output.request) cfg.initialLink output.proof H g.batchingIndex).statement
      (derive binary P cfg hashPublic) H = decoded.statement.statement := by
  have hs := (RuntimeAdaptiveVerifier.decode_spec binary P cfg earlier hashPublic
    draw output H decoded hd).1
  simp only [BackendQueries.Parent.statement,derive,hs,Option.map_some,Option.getD_some]

omit [Fintype C] [Inhabited (RuntimeVerifier.Family binary P cfg).Leaf] in
theorem opening_eq (output : Output) (H : Point → Digest × C) :
    (M).point output H g.openingIndex.val =
      (BackendPath.parent (encodings output.request) cfg.initialLink output.proof H g.batchingIndex).child
        g.batchingIndex_next (RuntimeVerifier.encodeResponses binary P cfg)
        ((H (BackendPath.parent (encodings output.request) cfg.initialLink output.proof H g.batchingIndex).point).1,
          RuntimeVerifier.responses binary P cfg output.proof) := by
  rw [RuntimeAdaptiveVerifier.point_eq]
  have h := BackendPath.opening_eq (encodings output.request) cfg.initialLink output.proof H
    g.batchingIndex g.batchingIndex_next (RuntimeVerifier.encodeResponses binary P cfg)
    (RuntimeVerifier.responses binary P cfg) (fun past => by
      exact Replay.Encoding.withOpening_block _ _ _ _ _)
  simpa only [g.openingIndex_val] using h

omit [Fintype C] in
/-- The accepted joint arithmetic, on its one recovered oracle, is covered
by rank, opening or the linked full-response pair event. -/
theorem failure_charged (output : Output) (H : Point → Digest × C) (decoded : Decoded)
    (hd : RuntimeAdaptiveVerifier.decode binary P cfg earlier hashPublic draw output H = some decoded)
    (hv : let a := authentication binary P cfg earlier cutOracle cutoff output H decoded
      JointResponse.Verify (First).participant a.statement a.oracle a.coin a.response decoded.query)
    (hf : Bad binary P cfg earlier cutOracle cutoff output H decoded) :
    let parent := BackendPath.parent (encodings output.request) cfg.initialLink output.proof H g.batchingIndex
    let response := ((H parent.point).1,RuntimeVerifier.responses binary P cfg output.proof)
    1 ≤ BackendFS.rank (First).participant cutOracle
        (RuntimeVerifier.batchingDecoder binary P cfg draw) parent H (H parent.point) ∨
      1 ≤ BackendFS.opening (First).participant (derive binary P cfg hashPublic)
        cutOracle (RuntimeVerifier.batchingDecoder binary P cfg draw)
        (RuntimeVerifier.queryDecoder binary P cfg) cutoff epsilon parent response H
        (H ((M).point output H g.openingIndex.val)) ∨
      1 ≤ BackendFS.high (First).participant (derive binary P cfg hashPublic)
        cutOracle (RuntimeVerifier.batchingDecoder binary P cfg draw)
        (RuntimeVerifier.queryDecoder binary P cfg) epsilon parent response H
        (H parent.point) (H ((M).point output H g.openingIndex.val)) := by
  let parent := BackendPath.parent (encodings output.request) cfg.initialLink output.proof H g.batchingIndex
  let response := ((H parent.point).1,RuntimeVerifier.responses binary P cfg output.proof)
  have hs := decoded_statement binary P cfg earlier hashPublic draw output H decoded hd
  have spec := RuntimeAdaptiveVerifier.decode_spec binary P cfg earlier hashPublic draw output H decoded hd
  have hc := spec.2.2.1
  have hq : decoded.query = RuntimeVerifier.queryDecoder binary P cfg
      (H ((M).point output H g.openingIndex.val)).2 := by
    simpa only [RuntimeVerifier.queryDecoder,RuntimeAdaptiveVerifier.point_eq] using spec.2.2.2
  have hopen := opening_eq binary P cfg earlier output H
  have hcontext := BackendPath.parent_context (encodings output.request) cfg.initialLink output.proof H g.batchingIndex
  have hv' : JointResponse.Verify (First).participant
      (parent.statement (derive binary P cfg hashPublic) H)
      (cutOracle H (parent.point : Point).context)
      (RuntimeVerifier.batchingDecoder binary P cfg draw (H parent.point).2) response.2
      (RuntimeVerifier.queryDecoder binary P cfg (H (parent.child g.batchingIndex_next
        (RuntimeVerifier.encodeResponses binary P cfg) response)).2) := by
    rw [hs,hcontext,← hc,← hopen,← hq]
    exact hv
  have hf' : JointResponse.failure (First).participant
        (parent.statement (derive binary P cfg hashPublic) H)
        (cutOracle H (parent.point : Point).context)
        (RuntimeVerifier.batchingDecoder binary P cfg draw (H parent.point).2) response.2 ∨
      NonrecursiveFS.decodedOutsideList (First).backend
        (parent.statement (derive binary P cfg hashPublic) H : JointResponse.Statement (First).participant)
        (cutOracle H (parent.point : Point).context)
        (RuntimeVerifier.batchingDecoder binary P cfg draw (H parent.point).2) response.2 cutoff := by
    rw [hs,hcontext,← hc]
    exact hf
  have h := BackendFS.failure_charged (First).participant
    (derive binary P cfg hashPublic) cutOracle
    (RuntimeVerifier.batchingDecoder binary P cfg draw) (RuntimeVerifier.queryDecoder binary P cfg)
    cutoff epsilon g.batchingIndex_next (RuntimeVerifier.encodeResponses binary P cfg)
    parent response H rfl hv' hf'
  rcases h with h | h | h
  · exact Or.inl h
  · refine Or.inr (Or.inl ?_)
    rw [hopen]
    exact h
  · refine Or.inr (Or.inr ?_)
    rw [hopen]
    exact h

end LfzkV2.Standalone.RuntimeAdaptiveBackend
