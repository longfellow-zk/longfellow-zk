import LfzkV2.Standalone.ZeroKnowledge.FrontendSimulationMessages
import LfzkV2.Standalone.ZeroKnowledge.FrontendParserApplication
import LfzkV2.Standalone.ZeroKnowledge.FrontendSimulationScalarAnswers

/-! The application parser recovers the simulator's actual payload and
compiled frontend rows (`Current.ZeroKnowledge.Frontend.SimulationParsed`
for one field). These are conclusions about the ordinary canonical reader,
rather than equalities supplied to a simulator correctness premise. -/
noncomputable section
namespace LfzkV2.Standalone.ZeroKnowledge.Frontend.SimulationParsed
open LfzkV2.Current hiding LayerPayload
open LfzkV2.Current.ZeroKnowledge LfzkV2.Current.ZeroKnowledge.Frontend
open SumcheckV2 Standalone.ApplicationSetup
open scoped Classical
set_option maxRecDepth 4096

theorem strictAnswer_value {g : Standalone.Geometry} {F' Authentication Key Base C : Type}
    (H : CompleteTranscript.Point (g := g) (F' := F')
      (Authentication := Authentication) (Key := Key) (Base := Base) → Digest × C)
    (fallback : C)
    (point : CompleteTranscript.Point (g := g) (F' := F')
      (Authentication := Authentication) (Key := Key) (Base := Base))
    (index : ℕ) (value : C)
    (read : ApplicationPrefix.strictAnswer point (point.priorAnswers H) index = some value) :
    value = AnswerTape.pointLookup H fallback point index := by
  unfold ApplicationPrefix.strictAnswer at read
  split at read
  · rename_i inside
    simp only [AnswerTape.pointLookup,dif_pos inside]
    exact (Option.some.inj read).symm
  · contradiction

theorem strictAnswer_lookup {g : Standalone.Geometry} {F' Authentication Key Base C : Type}
    (H : CompleteTranscript.Point (g := g) (F' := F')
      (Authentication := Authentication) (Key := Key) (Base := Base) → Digest × C)
    (fallback : C)
    (point : CompleteTranscript.Point (g := g) (F' := F')
      (Authentication := Authentication) (Key := Key) (Base := Base))
    (index : ℕ) (inside : index < point.rank) :
    ApplicationPrefix.strictAnswer point (point.priorAnswers H) index =
      some (AnswerTape.pointLookup H fallback point index) := by
  simp only [ApplicationPrefix.strictAnswer,AnswerTape.pointLookup,dif_pos inside]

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

theorem challenge_values :
    (result).delta = (fun i => samples.binary (AnswerTape.pointLookup H samples.fallback point
      (ApplicationPrefix.packingIndex S.g)) i.val) := by
  have tape := CanonicalSimulation.batching_tape S samples fmt
    binaryRequest metadata request root H initial coins
  have ranks := SimulationMessages.stage_ranks S samples fmt binaryRequest metadata request root H coins
  have packing := SimulationScalarAnswers.packing_values S samples W H (fmt.context request root) coins
  dsimp only at packing
  rw [tape,ranks.2] at packing
  exact packing

set_option backward.isDefEq.respectTransparency false in
theorem binary_frontend_rows (data : BinaryData S.binary C)
    (parsed : ApplicationPrefix.readBinary S.binary (ParserApplication.packing_degree S) id
      samples.binary samples.binaryNonzero samples.fallback point ((point).priorAnswers H) = some data) :
    data.frontend.rows = HonestRows.binaryRows S samples W H selected
      (simulateCircuit S.binary.circuit coins.binary)
      (fun i => ((result).packing.1 i).val) (result).delta (result).packing.2 := by
  have values := challenge_values S samples fmt binaryRequest metadata request root H initial coins
  have messages := SimulationMessages.binary_messages S samples fmt binaryRequest metadata request root H
    initial coins
  have rank := ((fmt.encoding binaryRequest metadata request).chain initial).point_rank
    proof H S.g.batchingIndex.isLt.le
  change (point).rank = S.g.batchingIndex.val at rank
  let plan := S.plan
  have shapeEq : S.g.binary = plan.frontend := rfl
  have window := ParserApplication.binary_window S _ plan shapeEq
  have wire := Parser.messages fmt binaryRequest metadata request initial proof H
    plan shapeEq S.g.batchingIndex.val S.g.batchingIndex.isLt.le window
  have payload : Parser.payload proof plan shapeEq = simulateCircuit S.binary.circuit coins.binary := by
    change (CompleteShape.bodyEquiv plan).symm
      (Eq.mp (congrArg (FrontendPayload B) shapeEq)
        (CompleteShape.bodyEquiv S.plan (simulateCircuit S.binary.circuit coins.binary))) = _
    exact (CompleteShape.bodyEquiv S.plan).symm_apply_apply _
  rw [payload] at wire
  have packing := strictAnswer_lookup H samples.fallback point (ApplicationPrefix.packingIndex S.g)
    (by rw [rank]; exact ParserApplication.positions S)
  have U := Parser.read_packingU fmt binaryRequest metadata request initial proof H
    S.g.batchingIndex.val S.g.batchingIndex.isLt.le S.g.packingNontrivial.ne'
    (ParserApplication.positions S).le
  have A := Parser.read_packingA fmt binaryRequest metadata request initial proof H
    S.g.batchingIndex.val S.g.batchingIndex.isLt.le le_rfl
  rw [CompleteFrontendBody.packingPair_eq S] at U A
  have pair : CompleteFrontendBody.packingEquiv S (CompleteFrontendBody.body S root result).packing =
      (fun i => ((result).packing.1 i).val,(result).packing.2) :=
    (CompleteFrontendBody.packingEquiv S).apply_symm_apply _
  rw [pair] at U A
  unfold ApplicationPrefix.readBinary at parsed
  simp only [Option.map_id] at parsed
  erw [U,packing,A] at parsed
  simp only [Option.bind_eq_bind,Option.bind_some,Option.map_some] at parsed
  erw [if_pos (by erw [rank]; exact window),wire] at parsed
  simp only [Option.bind_some] at parsed
  cases Option.some.inj parsed
  unfold BinaryData.frontend FrontendVerifier.PackedSetup.prepare Frontend.Packed.rows FrontendVerifier.constraints
  dsimp only [id_eq]
  erw [← values]
  symm
  exact congrArg
      (fun msg =>
        let circuit := S.binary.circuit
        let cs := (Linear.buildConstraints (circuit.proof msg 0)).getD ⟨[],zeroClaim⟩
        Layered.Packed.virtualRows S.binary.packing cs (circuit.inputWeights msg 0)
          S.binary.inputIndex S.binary.setup.virtualIndex S.binary.packedIndex
          (CellLayout.Binary.pad S.binary.words S.binary.degree S.binary.pads)
          (Current.Adapter.Circuit.bitValue ∘ S.binary.publicBits) S.binary.setup.virtualInputs
          (fun i => ((result).packing.1 i).val) (result).delta (result).packing.2) messages

end LfzkV2.Standalone.ZeroKnowledge.Frontend.SimulationParsed
