import LfzkV2.Standalone.ZeroKnowledge.FrontendSimulationParsed
import LfzkV2.Standalone.ZeroKnowledge.FrontendStatementShape

/-! Recover the complete canonical application statement from the public
frontend simulation (`Current.ZeroKnowledge.Frontend.SimulationSystem` for
one field). The parser, challenge coordinates, fingerprint query and
physical selector layout all follow from the runtime. -/
noncomputable section
namespace LfzkV2.Standalone.ZeroKnowledge.Frontend.SimulationSystem
open LfzkV2.Current hiding LayerPayload
open LfzkV2.Current.ZeroKnowledge LfzkV2.Current.ZeroKnowledge.Frontend
open SumcheckV2 Standalone.ApplicationSetup
open scoped Classical
set_option maxRecDepth 4096

variable {c : Standalone.CertifiedProfile} {B C : Type} [Field B] [Fintype B] [DecidableEq B] [Algebra (ZMod 2) B]
variable (S : Runtime c B)
variable (samples : CompleteSimulation.Samples B C)
variable {publicCount : ℕ} (fmt : Format S.g B publicCount)
variable (binaryRequest : (Fin publicCount → Bool) → Fin fmt.binaryPublic → B)
variable (metadata : fmt.RequestMetadata C)
variable (request : fmt.Request) (root : Digest)
variable (H : CompleteSimulation.Point S (Key := fmt.Key) (Base := fmt.Base) → Digest × C)
variable (initial : Digest) (coins : CompleteSimulation.Coins S)
local notation "W" => fmt.node binaryRequest metadata request root
local notation "selected" => CompleteSimulation.selectedState S samples W H
  (fmt.context request root) coins.fingerprints
local notation "result" => CompleteSimulation.simulate S samples W H (fmt.context request root) coins
local notation "proof" => (Standalone.Proof.mk (CompleteFrontendBody.body S root result) (fun _ => 0) :
  Replay.Output S.g B (OpeningBody.Authentication S.g))
local notation "point" => TranscriptV2.Chain.point
  (Replay.Encoding.chain (fmt.encoding binaryRequest metadata request) initial)
  proof H (Fin.val (Standalone.Geometry.batchingIndex S.g))

theorem initial_answer :
    (CompleteTranscript.step W H (CompleteTranscript.initial (fmt.context request root) samples.fallback)).1 =
      AnswerTape.pointLookup H samples.fallback point 0 := by
  have inside : 0 < S.g.roles.length := by rw [SimulationWrites.capacity S]; omega
  have answer := AnswerTape.step_answer_into W H samples.fallback
    (CompleteTranscript.initial (fmt.context request root) samples.fallback) (result).state inside
    (SimulationAnswers.first_future S samples W H (fmt.context request root) coins)
  rw [CanonicalSimulation.batching_tape S samples fmt binaryRequest
    metadata request root H initial coins] at answer
  exact answer

theorem decoded_rows (system)
    (decoded : ApplicationPrefix.decodeChecked S.binary (ParserApplication.packing_degree S) id
      samples.binary samples.binaryNonzero samples.fallback point ((point).priorAnswers H) = some system) :
    system.binary.rows = HonestRows.binaryRows S samples W H selected
      (simulateCircuit S.binary.circuit coins.binary)
      (fun i => ((result).packing.1 i).val) (result).delta (result).packing.2 ∧
      system.binaryLayout = CellLayout.selected S.binary.cells := by
  obtain ⟨data,parsedBinary,checked⟩ := ApplicationPrefix.decodeChecked_spec (g := S.g) (F' := B)
    S.binary (ParserApplication.packing_degree S) id samples.binary samples.binaryNonzero
    samples.fallback point ((point).priorAnswers H) system decoded
  have rowFields := StatementShape.decoded_rows S.binary data system checked
  have binaryRows := SimulationParsed.binary_frontend_rows S samples fmt
    binaryRequest metadata request root H initial coins data parsedBinary
  exact ⟨rowFields.1.trans binaryRows,rowFields.2⟩

theorem compiled_satisfies (system)
    (decoded : ApplicationPrefix.decodeChecked S.binary (ParserApplication.packing_degree S) id
      samples.binary samples.binaryNonzero samples.fallback point ((point).priorAnswers H) = some system)
    (selection : C → WitnessSelection.Coins B S.binary.Original)
    (statement : Standalone.Application.StatementData system
      ((ConcreteSetup.backend S.openings_lt S.nodes S.binary.cells).indexed S.g.affineRows))
    (compiled : StatementCompiler.compile (ConcreteSetup.backend S.openings_lt S.nodes S.binary.cells) system
      (BackendStatement.addresses S.openings_lt S.nodes) S.g.affineRows
      (selection (AnswerTape.pointLookup H samples.fallback point 0)) coins.fingerprints = some statement)
    (flatB : Fin (S.binary.cells+2) → B)
    (binaryRows : RowsHold
      (HonestRows.binaryRows S samples W H selected (simulateCircuit S.binary.circuit coins.binary)
        (fun i => ((result).packing.1 i).val) (result).delta (result).packing.2 ++
        FingerprintRows.rows (fun i => CellLayout.selected S.binary.cells (.inl i))
          (fun i => CellLayout.selected S.binary.cells (.inr i))
          (selection (CompleteTranscript.step W H
            (CompleteTranscript.initial (fmt.context request root) samples.fallback)).1) coins.fingerprints) flatB) :
    statement.statement.Satisfies (Backend.logical (BackendCells.tableau (c := c) flatB)) := by
  have rowFields := decoded_rows S samples fmt binaryRequest metadata request root H initial coins system decoded
  have first := initial_answer S samples fmt binaryRequest metadata request root H initial coins
  apply BackendStatement.compile_satisfies S.openings_lt S.nodes system S.g.affineRows
    (selection (AnswerTape.pointLookup H samples.fallback point 0)) coins.fingerprints statement compiled flatB
  rw [rowFields.1,rowFields.2,← first]
  exact binaryRows

end LfzkV2.Standalone.ZeroKnowledge.Frontend.SimulationSystem
