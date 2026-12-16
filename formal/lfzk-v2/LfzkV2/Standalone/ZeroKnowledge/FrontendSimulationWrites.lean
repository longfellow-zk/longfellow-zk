import LfzkV2.Standalone.ZeroKnowledge.FrontendSimulationHistory
import LfzkV2.Standalone.ZeroKnowledge.FrontendWriteLog
import LfzkV2.Standalone.ZeroKnowledge.FrontendScheduleLength
import LfzkV2.Standalone.BackendPositions

/-! Public stage bookkeeping for the exact frontend write log
(`Current.ZeroKnowledge.Frontend.SimulationWrites` for one field). Query
counts depend only on the normalized public schedule. The log contains the
initial carried writes once and starts every subsequent boundary empty. -/
noncomputable section
namespace LfzkV2.Standalone.ZeroKnowledge.Frontend.SimulationWrites
open LfzkV2.Current hiding LayerPayload
open LfzkV2.Current.ZeroKnowledge LfzkV2.Current.ZeroKnowledge.Frontend
open SumcheckV2
open scoped Classical

section Readers
variable {g : Standalone.Geometry} {F' : Type} {Authentication Key Base C F Pad : Type}
variable [Field F] (field : F' ≃ F)
variable (base : (i : Fin g.roles.length) → (Fin (i.val+1) → ProtocolWrites.Fresh g F') →
  (Fin i.val → C) → Base)
variable (H : CompleteTranscript.Point (g := g) (F' := F')
  (Authentication := Authentication) (Key := Key) (Base := Base) → Digest × C)

omit [Field F] in
theorem step_rank (state : CompleteTranscript.State g F' Key Base C) :
    (CompleteTranscript.step base H state).2.rank.val = min g.roles.length (state.rank.val+1) := by
  have counted := Frontend.ScheduleLength.step_counter base state H
  rw [Frontend.ScheduleLength.step_output] at counted
  exact counted

theorem read_rank (decode : C → ℕ → F) (nonzero : C → {r : F // r ≠ 0})
    {out input : ℕ} {body : Layered.Circuit F out input}
    (plan : FrontendSchedule.Plan F body) (ids : Layered.Replay.PadPlan (Pad := Pad) body)
    (payload : Layered.Replay.Payload body) (state : CompleteTranscript.State g F' Key Base C)
    (continuing : Bool) :
    (readSetup (CompleteTranscript.reader field decode nonzero base H)
      plan ids payload state continuing).2.rank.val =
        min g.roles.length (state.rank.val+Frontend.ScheduleLength.circuitFuel plan continuing) := by
  rw [Prefix.circuit_state,Frontend.ScheduleLength.execute_counter,Frontend.ScheduleLength.circuit_length]

end Readers

variable {c : Standalone.CertifiedProfile} {B : Type} [Field B] [Fintype B] [DecidableEq B] [Algebra (ZMod 2) B]
variable (S : Runtime c B) {Key Base C : Type}
variable (samples : CompleteSimulation.Samples B C)
variable (base : CompleteSimulation.BaseWriter S (Base := Base) (C := C))
variable (H : CompleteSimulation.Point S (Key := Key) (Base := Base) → Digest × C)

theorem capacity : S.g.roles.length = Frontend.ScheduleLength.circuitFuel S.plan false+4 := by
  have length := S.g.roles_length
  rw [if_neg S.g.packingNontrivial.ne'] at length
  rw [Frontend.ScheduleLength.circuitFuel_roles S.plan .binary]
  change S.g.roles.length = (S.plan.frontend.roles .binary).length+4
  change S.g.roles.length = (S.plan.frontend.roles .binary).length+1+3 at length
  omega

def writes (coins : CompleteSimulation.Coins S) : List (CompleteSimulation.Fresh S) :=
  [WriteLog.empty] ++
    WriteLog.snapshots (Equiv.refl B) { fingerprints := some coins.fingerprints }
      (Prefix.circuit S.plan (simulateCircuit S.binary.circuit coins.binary) false) ++
    [{ packingU := some (fun i => ((Packing.simulate S.binary.basis (CompleteSimulation.pivot S)
      coins.packing).1 i).val) }]

theorem selected_properties (context : Key) (fingerprints : B × B) :
    let state := CompleteSimulation.selectedState S samples base H context fingerprints
    state.rank.val = 1 ∧ WriteLog.log state = [WriteLog.empty] ∧
      state.pending = { fingerprints := some fingerprints } := by
  have inside : 0 < S.g.roles.length := by
    have length := S.g.roles_length
    omega
  simp only [CompleteSimulation.selectedState,
    CompleteTranscript.step_query base H (CompleteTranscript.initial context samples.fallback) inside]
  exact ⟨rfl,rfl,rfl⟩

theorem binary_properties
    (start : CompleteSimulation.State S (Key := Key) (Base := Base) (C := C))
    (payload : Layered.Replay.Payload S.binary.circuit)
    (fits : start.rank.val+Frontend.ScheduleLength.circuitFuel S.plan false ≤ S.g.roles.length) :
    let result := CompleteSimulation.binaryReplay S samples base H start payload
    result.2.rank.val = start.rank.val+Frontend.ScheduleLength.circuitFuel S.plan false ∧
      WriteLog.log result.2 = WriteLog.log start ++
        WriteLog.snapshots (Equiv.refl B) start.pending (Prefix.circuit S.plan payload false) ∧
      result.2.pending = {} := by
  have readFits : start.rank.val+(Prefix.circuit S.plan payload false).length ≤ S.g.roles.length := by
    rw [Frontend.ScheduleLength.circuit_length]
    exact fits
  refine ⟨?_,?_,?_⟩
  · change (readSetup (CompleteTranscript.reader (Equiv.refl B) samples.binary samples.binaryNonzero base H)
      S.plan S.binary.padPlan payload start false).2.rank.val = _
    rw [read_rank]
    exact Nat.min_eq_right fits
  · exact WriteLog.circuit_log (Equiv.refl B) base H samples.binary samples.binaryNonzero
      S.plan S.binary.padPlan payload false start readFits
  · exact WriteLog.circuit_pending (Equiv.refl B) base H samples.binary samples.binaryNonzero
      S.plan S.binary.padPlan payload start readFits

theorem simulate_properties (context : Key) (coins : CompleteSimulation.Coins S) :
    let result := CompleteSimulation.simulate S samples base H context coins
    result.state.rank.val = S.g.batchingIndex.val ∧
      WriteLog.log result.state = writes S coins ∧
      result.state.pending = { packingA := some (Packing.simulate S.binary.basis
        (CompleteSimulation.pivot S) coins.packing).2 } := by
  let selected := CompleteSimulation.selectedState S samples base H context coins.fingerprints
  let read := CompleteSimulation.binaryReplay S samples base H selected
    (simulateCircuit S.binary.circuit coins.binary)
  let packing := Packing.simulate S.binary.basis (CompleteSimulation.pivot S) coins.packing
  let pending := CompleteTranscript.bind read.2 fun old => { old with packingU := some (fun i => (packing.1 i).val) }
  let packed := CompleteTranscript.step base H pending
  have cap := capacity S
  have selectedFacts := selected_properties S samples base H context coins.fingerprints
  have binaryFacts := binary_properties S samples base H selected
    (simulateCircuit S.binary.circuit coins.binary) (by
      rw [selectedFacts.1,cap]
      omega)
  have readRank : read.2.rank.val = Frontend.ScheduleLength.circuitFuel S.plan false+1 := by
    rw [binaryFacts.1,selectedFacts.1]
    omega
  have inside : pending.rank.val < S.g.roles.length := by
    change read.2.rank.val < _
    rw [readRank,cap]
    omega
  have pendingValue : pending.pending = { packingU := some (fun i => (packing.1 i).val) } := by
    change { read.2.pending with packingU := some (fun i => (packing.1 i).val) } = _
    rw [binaryFacts.2.2]
  have packedRank : packed.2.rank.val = read.2.rank.val+1 := by
    rw [step_rank]
    exact Nat.min_eq_right (by change read.2.rank.val+1 ≤ _; omega)
  have packedLog := WriteLog.step_log base H pending inside
  have packedPending := WriteLog.step_pending base H pending inside
  change packed.2.rank.val = _ ∧ WriteLog.log packed.2 = _ ∧
    { packed.2.pending with packingA := some packing.2 } = _
  refine ⟨?_,?_,?_⟩
  · rw [packedRank,readRank]
    have batch := S.g.batchingIndex_add_two
    omega
  · rw [packedLog,WriteLog.bind_log,pendingValue,binaryFacts.2.1,selectedFacts.2.1,selectedFacts.2.2]
    simp only [writes,List.append_assoc,List.cons_append]
    rfl
  · rw [packedPending]

end LfzkV2.Standalone.ZeroKnowledge.Frontend.SimulationWrites
