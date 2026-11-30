import LfzkV2.Standalone.ZeroKnowledge.FrontendSimulationSystem
import LfzkV2.Standalone.ZeroKnowledge.FrontendHonestRunRows

/-! Reindexing the honest frontend coins preserves the complete public
statement, and that statement is true on the original physical cells
(`Current.ZeroKnowledge.Frontend.FullSatisfaction` for one field). Only
ordinary circuit truth is supplied. Input packing, fingerprint equations,
canonical parsing and the backend compiler are all accounted for by the
concrete runtime lemmas. -/
noncomputable section
namespace LfzkV2.Standalone.ZeroKnowledge.Frontend.FullSatisfaction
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
variable (initial : Digest)
variable (original : Fin S.binary.nPrivate → Bool)
variable (valid : S.binary.circuit.Satisfies (CompleteHonest.arrayOf S original))
variable (pivotOne : S.binary.basis (CompleteSimulation.pivot S) = 1)
local notation "W" => fmt.node binaryRequest metadata request root
variable (selection : C → WitnessSelection.Coins B S.binary.Original)
variable (tape : CompleteHonest.Tape S) (masks : CompleteHonest.Masks (B := B))
local notation "coins" => FullCoupling.coupling S samples W H (fmt.context request root)
  original valid pivotOne selection (tape,masks)
local notation "result" => CompleteSimulation.simulate S samples W H (fmt.context request root) coins
local notation "proof" => (Standalone.Proof.mk (CompleteFrontendBody.body S root result) (fun _ => 0) :
  Replay.Output S.g B (OpeningBody.Authentication S.g))
local notation "point" => TranscriptV2.Chain.point
  (Replay.Encoding.chain (fmt.encoding binaryRequest metadata request) initial)
  proof H (Fin.val (Standalone.Geometry.batchingIndex S.g))

theorem compiled_satisfies (system)
    (decoded : ApplicationPrefix.decodeChecked S.binary (ParserApplication.packing_degree S) id
      samples.binary samples.binaryNonzero samples.fallback point ((point).priorAnswers H) = some system)
    (statement : Standalone.Application.StatementData system
      ((ConcreteSetup.backend S.openings_lt S.nodes S.binary.cells).indexed S.g.affineRows))
    (compiled : StatementCompiler.compile (ConcreteSetup.backend S.openings_lt S.nodes S.binary.cells) system
      (BackendStatement.addresses S.openings_lt S.nodes) S.g.affineRows
      (selection (AnswerTape.pointLookup H samples.fallback point 0)) (coins).fingerprints = some statement) :
    statement.statement.Satisfies (Backend.logical (BackendCells.tableau (c := c)
      (CompleteHonest.binaryCells S original tape ((finTwoArrowEquiv B).symm masks)))) := by
  have truth := HonestRunRows.run_rows S samples W H selection (fmt.context request root)
    original tape masks valid
  have view := FullCoupling.coupling_view S samples W H (fmt.context request root)
    original valid pivotOne selection tape masks
  generalize coinsEq : coins = publicCoins at *
  clear coinsEq
  dsimp only at truth
  rw [view] at truth
  exact SimulationSystem.compiled_satisfies S samples fmt binaryRequest
    metadata request root H initial publicCoins system decoded selection statement compiled
    (CompleteHonest.binaryCells S original tape ((finTwoArrowEquiv B).symm masks)) truth.2

theorem statement_exists :
    ∃ (system : RuntimeVerifier.System S.binary (C := C))
      (statement : Standalone.Application.StatementData system
        ((ConcreteSetup.backend S.openings_lt S.nodes S.binary.cells).indexed S.g.affineRows)),
      ApplicationPrefix.decodeChecked S.binary (ParserApplication.packing_degree S) id
        samples.binary samples.binaryNonzero samples.fallback point ((point).priorAnswers H) = some system ∧
      StatementCompiler.compile (ConcreteSetup.backend S.openings_lt S.nodes S.binary.cells) system
        (BackendStatement.addresses S.openings_lt S.nodes) S.g.affineRows
        (selection (AnswerTape.pointLookup H samples.fallback point 0)) (coins).fingerprints = some statement ∧
      statement.statement.Satisfies (Backend.logical (BackendCells.tableau (c := c)
        (CompleteHonest.binaryCells S original tape ((finTwoArrowEquiv B).symm masks)))) := by
  have pair : CompleteFrontendBody.packingEquiv S (proof).body.packing =
      (fun i => ((result).packing.1 i).val,(result).packing.2) :=
    (CompleteFrontendBody.packingEquiv S).apply_symm_apply _
  have trace : ∀ i, DualPacking.ArtinSchreier.traceF (F := B) (ZMod 2)
      ((CompleteFrontendBody.packingEquiv S (proof).body.packing).1 i) = 0 := by
    intro i
    rw [pair]
    have zero := LinearMap.mem_ker.mp ((result).packing.1 i).property
    change algebraMap (ZMod 2) B (Algebra.trace (ZMod 2) B (((result).packing.1 i).val)) = 0
    rw [zero,map_zero]
  obtain ⟨system,decoded⟩ := ParserApplication.decode_success S fmt binaryRequest
    metadata request initial proof H samples S.binary S.plan rfl (ParserApplication.packing_degree S) trace
  obtain ⟨data,_,checked⟩ := ApplicationPrefix.decodeChecked_spec (g := S.g) (F' := B) S.binary
    (ParserApplication.packing_degree S) id samples.binary samples.binaryNonzero
    samples.fallback point ((point).priorAnswers H) system decoded
  obtain ⟨statement,compiled⟩ := StatementShape.compile_success S.binary data S.plan S.g rfl
    (ParserApplication.packing_degree S) (ConcreteSetup.backend S.openings_lt S.nodes S.binary.cells)
    (BackendStatement.addresses S.openings_lt S.nodes)
    (selection (AnswerTape.pointLookup H samples.fallback point 0)) (coins).fingerprints system checked
  exact ⟨system,statement,decoded,compiled,
    compiled_satisfies S samples fmt binaryRequest metadata request root H
      initial original valid pivotOne selection tape masks system decoded statement compiled⟩

end LfzkV2.Standalone.ZeroKnowledge.Frontend.FullSatisfaction
