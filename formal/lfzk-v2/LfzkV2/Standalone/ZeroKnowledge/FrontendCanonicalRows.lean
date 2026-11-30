import LfzkV2.Standalone.CanonicalRequest
import LfzkV2.Standalone.ZeroKnowledge.RequestedPublic
import LfzkV2.Standalone.ZeroKnowledge.FrontendFullSatisfaction
import LfzkV2.Standalone.ZeroKnowledge.FrontendRuntimeStatement
import LfzkV2.Standalone.ZeroKnowledge.CompleteCanonicalReaders

/-! Transport the frontend statement-truth proof to the literal canonical
reader (`Current.ZeroKnowledge.FrontendCanonicalRows` for one field). No new
row-correctness or privacy argument is introduced. The honest witness enters
only through `Valid`: the trusted circuit accepts the request's public bits
together with the honest private bits. -/
noncomputable section
namespace LfzkV2.Standalone.ZeroKnowledge.FrontendCanonicalRows
open LfzkV2.Current hiding LayerPayload
open LfzkV2.Current.ZeroKnowledge LfzkV2.Current.ZeroKnowledge.Frontend
open LfzkV2.Standalone.ZeroKnowledge.Frontend
open SumcheckV2 Standalone.ApplicationSetup
open scoped Classical
set_option maxRecDepth 4096

variable {c : Standalone.CertifiedProfile} {B : Type} [Field B] [Fintype B] [DecidableEq B] [Algebra (ZMod 2) B]
variable (S : Runtime c B)
variable (metadata : S.fmt.RequestMetadata S.protocol.Answer)
variable (original : S.fmt.Request → Fin S.binary.nPrivate → Bool)
variable (H : S.fmt.Point → Digest × S.protocol.Answer)
local notation "Request" => S.fmt.Request
local notation "Coins" => CompleteHonest.Tape S × CompleteHonest.Masks (B := B)
local notation "BinaryRequest" => CanonicalRuntime.binaryRequest S.binary S.protocol.P S.fmt S.protocol.cfg rfl

/-- The runtime with the request's public bits. -/
abbrev requested (request : S.fmt.Request) := S.withBits request.publicBits
abbrev samples := CompleteSimulator.samples S S.protocol.cfg
abbrev writer (request : S.fmt.Request) (root : Digest) :=
  CompleteSimulator.base S metadata S.protocol.cfg request root
abbrev selection := fun answer => S.protocol.cfg.fingerprintBinary answer

/-- The honest prover's witness relation at a request: the trusted circuit
accepts the request's public bits and the honest private bits. -/
def Valid (request : Request) : Prop :=
  (requested S request).binary.circuit.Satisfies (CompleteHonest.arrayOf (requested S request) (original request))

def cells (coins : Coins) (request : Request) :=
  BackendCells.tableau (c := c) (CompleteHonest.binaryCells (requested S request) (original request)
    (RequestedSimulator.privateFrontendEquiv S request.publicBits coins.1) ((finTwoArrowEquiv B).symm coins.2))

def honestBody (coins : Coins) (request : Request) (root : Digest) :=
  CompleteFrontendBody.rawBody (requested S request) root
    (CompleteHonest.run (requested S request) (samples S) (writer S metadata request root) H (selection S)
      (S.fmt.context request root) (original request)
      (RequestedSimulator.privateFrontendEquiv S request.publicBits coins.1) coins.2)

set_option backward.isDefEq.respectTransparency false in
theorem exists_satisfied (coins : Coins) (request : Request) (root : Digest)
    (pivotOne : S.binary.basis (CompleteSimulation.pivot S) = 1)
    (valid : Valid S original request) :
    ∃ data,
      CompleteCanonicalVerifier.statementAt S metadata request (honestBody S metadata original H coins request root) H =
        some data ∧
      data.2.statement.Satisfies (Backend.logical (cells S original coins request)) := by
  let source := RequestedSimulator.privateFrontendEquiv S request.publicBits coins.1
  let publicCoins := FullCoupling.coupling (requested S request) (samples S) (writer S metadata request root) H (S.fmt.context request root)
    (original request) valid pivotOne (selection S) (source,coins.2)
  let result := CompleteSimulation.simulate (requested S request) (samples S) (writer S metadata request root) H
    (S.fmt.context request root) publicCoins
  let body := CompleteFrontendBody.body (requested S request) root result
  let proof : Replay.Output S.g B (OpeningBody.Authentication S.g) := ⟨body,fun _ => 0⟩
  let E := S.fmt.encoding BinaryRequest metadata request
  let point := (E.chain S.protocol.cfg.initialLink).point proof H S.g.batchingIndex.val
  have view : honestBody S metadata original H coins request root = body := by
    have coupled := FullCoupling.coupling_view (requested S request) (samples S) (writer S metadata request root) H
      (S.fmt.context request root) (original request) valid pivotOne (selection S) source coins.2
    convert congrArg (CompleteFrontendBody.rawBody (requested S request) root) coupled using 1 <;> rfl
  obtain ⟨system,statement,decoded,compiled,holds⟩ := FullSatisfaction.statement_exists (requested S request) (samples S) S.fmt
    BinaryRequest metadata request root H S.protocol.cfg.initialLink
    (original request) valid pivotOne (selection S) source coins.2
  have pointEq : CompleteCanonicalVerifier.batchingPoint S metadata request body H = point := by
    unfold CompleteCanonicalVerifier.batchingPoint
    exact BackendPath.parent_point _ _ _ _ _
  have hbits := CanonicalRuntime.hashPublic_replay S.binary S.protocol.P S.fmt S.protocol.cfg rfl metadata request
    S.protocol.cfg.initialLink proof H S.g.batchingIndex.val
  have application : RuntimeAdaptive.application S.binary S.protocol.P
      (CompleteCanonicalVerifier.publicConfig S) S.fmt.hashPublic point (point.priorAnswers H) = some system := by
    rw [RequestedApplication.application_eq _ _ _ _ point (point.priorAnswers H) request.publicBits hbits]
    exact decoded
  have rank := (E.chain S.protocol.cfg.initialLink).point_rank proof H S.g.batchingIndex.isLt.le
  change point.rank = S.g.batchingIndex.val at rank
  have fingerprint := SimulationParsed.strictAnswer_lookup H (samples S).fallback point 0 (by
    rw [rank]
    have positive := ParserApplication.positions S
    simp only [ApplicationPrefix.packingIndex,Standalone.Geometry.binaryStart] at positive
    omega)
  have targets := Parser.read_fingerprints S.fmt BinaryRequest metadata request S.protocol.cfg.initialLink proof H
    S.g.batchingIndex.val S.g.batchingIndex.isLt.le
    (le_trans (Nat.le_add_right _ _) (ParserApplication.positions S).le)
  have parsed : CompleteCanonicalVerifier.statementAt S metadata request body H = some ⟨system,statement⟩ := by
    unfold CompleteCanonicalVerifier.statementAt
    rw [pointEq]
    dsimp only
    unfold RuntimeAdaptive.statementAt
    erw [application,BackendStatement.addresses_checked S.openings_lt S.nodes,fingerprint,targets]
    simp only [Option.bind_eq_bind,Option.bind_some]
    erw [compiled]
    rfl
  refine ⟨⟨system,statement⟩,?_,?_⟩
  · rw [view]
    exact parsed
  · exact holds

def publicBody (coins : CompleteSimulation.Coins S) (request : Request) (root : Digest) :=
  CompleteFrontendBody.body (requested S request) root
    (CompleteSimulation.simulate (requested S request) (samples S) (writer S metadata request root) H (S.fmt.context request root)
      (RequestedSimulator.publicFrontendEquiv S request.publicBits coins))

def frontendCoupling (request : Request) (root : Digest)
    (pivotOne : S.binary.basis (CompleteSimulation.pivot S) = 1) (valid : Valid S original request) :
    Coins ≃ CompleteSimulation.Coins S :=
  ((RequestedSimulator.privateFrontendEquiv S request.publicBits).prodCongr
      (Equiv.refl (CompleteHonest.Masks (B := B)))).trans
    ((FullCoupling.coupling (requested S request) (samples S) (writer S metadata request root) H (S.fmt.context request root)
      (original request) valid pivotOne (selection S)).trans
        (RequestedSimulator.publicFrontendEquiv S request.publicBits).symm)

theorem frontend_view (request : Request) (root : Digest)
    (pivotOne : S.binary.basis (CompleteSimulation.pivot S) = 1) (valid : Valid S original request)
    (coins : Coins) :
    honestBody S metadata original H coins request root =
      publicBody S metadata H (frontendCoupling S metadata original H request root pivotOne valid coins)
        request root := by
  let source := RequestedSimulator.privateFrontendEquiv S request.publicBits coins.1
  have coupled := FullCoupling.coupling_view (requested S request) (samples S) (writer S metadata request root) H
    (S.fmt.context request root) (original request) valid pivotOne (selection S) source coins.2
  simpa only [honestBody,publicBody,frontendCoupling,Equiv.trans_apply,Equiv.prodCongr_apply,
    Equiv.refl_apply,Equiv.apply_symm_apply,Prod.map,CompleteFrontendBody.body] using
      congrArg (CompleteFrontendBody.rawBody (requested S request) root) coupled

end LfzkV2.Standalone.ZeroKnowledge.FrontendCanonicalRows
