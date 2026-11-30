import LfzkV2.Standalone.CanonicalRequest
import LfzkV2.Standalone.CanonicalRuntime
import LfzkV2.Standalone.ZeroKnowledge.FrontendParserApplication
import LfzkV2.Standalone.ZeroKnowledge.FrontendStatementShape
import LfzkV2.Standalone.ZeroKnowledge.BackendStatement

/-! Nonfailure of the actual standalone statement reader
(`Current.ZeroKnowledge.Frontend.RuntimeStatement` for one field). The
configuration is the runtime's, with its fixed field projection and row
count. None of these callbacks is an assumed equality with an independently
supplied verifier. -/
noncomputable section
set_option maxRecDepth 4096
namespace LfzkV2.Standalone.ZeroKnowledge.Frontend.RuntimeStatement
open LfzkV2.Current hiding LayerPayload
open LfzkV2.Current.ZeroKnowledge LfzkV2.Current.ZeroKnowledge.Frontend
open SumcheckV2 Standalone.ApplicationSetup
open scoped Classical

variable {c : Standalone.CertifiedProfile} {B : Type} [Field B] [Fintype B] [DecidableEq B] [Algebra (ZMod 2) B]
variable (S : Runtime c B)

local notation "Cfg" => S.protocol.cfg
local notation "Public" => CompleteCanonicalVerifier.publicConfig S
local notation "BinaryRequest" => CanonicalRuntime.binaryRequest S.binary S.protocol.P S.fmt Cfg rfl

variable (metadata : S.fmt.RequestMetadata S.protocol.Answer)
variable (request : S.fmt.Request)
variable (proof : CanonicalRequest.Output (g := S.g) (F' := B))
variable (H : S.fmt.Point → Digest × S.protocol.Answer)

local notation "E" => S.fmt.encoding BinaryRequest metadata request
local notation "point" => TranscriptV2.Chain.point (Replay.Encoding.chain E (RuntimeVerifier.Public.initialLink Cfg))
  proof H (Fin.val (Standalone.Geometry.batchingIndex S.g))
local notation "past" => Input.priorAnswers
  (TranscriptV2.Chain.point (Replay.Encoding.chain E (RuntimeVerifier.Public.initialLink Cfg))
    proof H (Fin.val (Standalone.Geometry.batchingIndex S.g))) H

set_option backward.isDefEq.respectTransparency false in
theorem success
    (trace : ∀ i, DualPacking.ArtinSchreier.traceF (F := B) (ZMod 2)
      ((CompleteFrontendBody.packingEquiv S proof.body.packing).1 i) = 0) :
    ∃ result, RuntimeAdaptive.statementAt S.binary S.protocol.P Public S.fmt.hashPublic point past = some result := by
  let samples := CompleteSimulator.samples S Cfg
  have decoded := ParserApplication.decode_requested S S.fmt BinaryRequest
    metadata request (RuntimeVerifier.Public.initialLink Cfg) proof H samples request.publicBits trace
  obtain ⟨system,hdecoded⟩ := decoded
  have hbits := CanonicalRuntime.hashPublic_replay S.binary S.protocol.P S.fmt Cfg rfl metadata request
    (RuntimeVerifier.Public.initialLink Cfg) proof H S.g.batchingIndex.val
  have application : RuntimeAdaptive.application S.binary S.protocol.P Public S.fmt.hashPublic
      point past = some system := by
    rw [RequestedApplication.application_eq _ _ _ _ point past request.publicBits hbits]
    exact hdecoded
  obtain ⟨data,_,checked⟩ := ApplicationPrefix.decodeChecked_spec (g := S.g) (F' := B)
    (RuntimeAdaptive.binaryWithBits S.binary request.publicBits) (ParserApplication.packing_degree S) id
    samples.binary samples.binaryNonzero samples.fallback point past system hdecoded
  let layout := BackendStatement.addresses (cellsB := S.binary.cells) S.openings_lt S.nodes
  let fingerprint := (H (((E).chain (RuntimeVerifier.Public.initialLink Cfg)).point proof H 0)).2
  have binaryPositive : 0 < S.g.batchingIndex.val := by
    have pos := ParserApplication.positions S
    simp only [ApplicationPrefix.packingIndex,Standalone.Geometry.binaryStart] at pos
    omega
  have coefficients := Parser.strictAnswer S.fmt BinaryRequest metadata request
    (RuntimeVerifier.Public.initialLink Cfg) proof H S.g.batchingIndex.val S.g.batchingIndex.isLt.le 0
    binaryPositive
  have targets := Parser.read_fingerprints S.fmt BinaryRequest metadata request
    (RuntimeVerifier.Public.initialLink Cfg) proof H S.g.batchingIndex.val S.g.batchingIndex.isLt.le
    (le_trans (Nat.le_add_right _ _) (ParserApplication.positions S).le)
  obtain ⟨statement,compiled⟩ := StatementShape.compile_success
    (RuntimeAdaptive.binaryWithBits S.binary request.publicBits) data S.plan S.g rfl
    (ParserApplication.packing_degree S) (ConcreteSetup.backend S.openings_lt S.nodes S.binary.cells) layout
    ((Cfg).fingerprintBinary fingerprint) proof.body.fingerprints system checked
  unfold RuntimeAdaptive.statementAt
  erw [application,BackendStatement.addresses_checked S.openings_lt S.nodes,coefficients,targets]
  refine ⟨⟨system,statement⟩,?_⟩
  simp only [Option.bind_eq_bind,Option.bind_some]
  erw [compiled]
  rfl

end LfzkV2.Standalone.ZeroKnowledge.Frontend.RuntimeStatement
