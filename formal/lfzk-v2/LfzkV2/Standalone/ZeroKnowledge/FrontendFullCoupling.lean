import LfzkV2.Standalone.ZeroKnowledge.FrontendGlobalCoins
import LfzkV2.Standalone.ZeroKnowledge.FrontendCompleteCoupling
import LfzkV2.Standalone.ZeroKnowledge.FrontendCompletePacking

/-! The whole frontend coin change follows the public order of messages
(`Current.ZeroKnowledge.Frontend.FullCoupling` for one field). Later fibers
are indexed by earlier public payloads, including the fingerprints. Only the
coupling recovers private cells; the public simulator remains the forward
sampler in `CompleteSimulation`.

The committed bits are the honest witness itself: there is no adapter, so
the only premise is that the trusted circuit accepts the honest input array
(`valid`), in place of the mdoc hash checks. -/
noncomputable section
set_option maxRecDepth 4096
namespace LfzkV2.Standalone.ZeroKnowledge.Frontend.FullCoupling
open LfzkV2.Current hiding LayerPayload
open LfzkV2.Current.ZeroKnowledge LfzkV2.Current.ZeroKnowledge.Frontend
open SumcheckV2
open scoped Classical

variable {c : Standalone.CertifiedProfile} {B : Type} [Field B] [Fintype B] [DecidableEq B] [Algebra (ZMod 2) B]
variable (S : Runtime c B) {Key Base C : Type}
variable (samples : CompleteSimulation.Samples B C)
variable (base : CompleteSimulation.BaseWriter S (Base := Base) (C := C))
variable (H : CompleteSimulation.Point S (Key := Key) (Base := Base) → Digest × C)
variable (context : Key) (original : Fin S.binary.nPrivate → Bool)

local notation "selected" responses =>
  CompleteSimulation.selectedState S samples base H context responses

def binaryStage (responses : CompleteHonest.Masks (B := B)) :
    CircuitTape S.binary.circuit ≃ CircuitTape S.binary.circuit :=
  CompleteCoupling.binaryEquiv S samples base H (selected responses) (CompleteHonest.arrayOf S original)

/-- The source of a public prefix recovers the original pads. Packing coins
are recovered last. -/
def source (responses : CompleteHonest.Masks (B := B)) (binaryCoin : CircuitTape S.binary.circuit) :
    CompleteHonest.Tape S where
  binary := (binaryStage S samples base H context original responses).symm binaryCoin
  packing := 0

theorem source_payload (responses : CompleteHonest.Masks (B := B)) (binaryCoin : CircuitTape S.binary.circuit) :
    CompleteHonest.binaryMessageEquiv S samples base H (selected responses) (CompleteHonest.arrayOf S original)
      (source S samples base H context original responses binaryCoin).binary =
        simulateCircuit S.binary.circuit binaryCoin := by
  exact (CompleteCoupling.binaryEquiv_payload S samples base H _ _ _).symm.trans
    (congrArg (simulateCircuit S.binary.circuit)
      ((binaryStage S samples base H context original responses).apply_symm_apply binaryCoin))

def packingBase (responses : CompleteHonest.Masks (B := B)) (binaryCoin : CircuitTape S.binary.circuit) :=
  CompleteHonest.packingInstance S samples base H (selected responses)
    (simulateCircuit S.binary.circuit binaryCoin) original
    (source S samples base H context original responses binaryCoin)

variable (valid : S.binary.circuit.Satisfies (CompleteHonest.arrayOf S original))

include valid in
theorem packingBase_valid (responses : CompleteHonest.Masks (B := B)) (binaryCoin : CircuitTape S.binary.circuit) :
    let inst := packingBase S samples base H context original responses binaryCoin
    inst.target = inst.trueValue := by
  let recovered := source S samples base H context original responses binaryCoin
  have h := CompletePacking.packingInstance_valid S samples base H (selected responses) original recovered valid
  have hmessages := source_payload S samples base H context original responses binaryCoin
  exact Eq.mp (congrArg (fun payload =>
    let inst := CompleteHonest.packingInstance S samples base H (selected responses) payload original recovered
    inst.target = inst.trueValue) hmessages) h

def packingDelta (responses : CompleteHonest.Masks (B := B)) (binaryCoin : CircuitTape S.binary.circuit)
    (u : Fin S.binary.degree → DualPacking.ArtinSchreier.Masking.TraceZero (ZMod 2) B)
    (i : Fin S.binary.degree) : B :=
  let read := CompleteSimulation.binaryReplay S samples base H (selected responses)
    (simulateCircuit S.binary.circuit binaryCoin)
  let state := CompleteTranscript.bind read.2 fun writes => { writes with packingU := some (fun i => (u i).val) }
  samples.binary (CompleteTranscript.step base H state).1 i.val

variable (pivotOne : S.binary.basis (CompleteSimulation.pivot S) = 1)

def packingStage (responses : CompleteHonest.Masks (B := B)) (binaryCoin : CircuitTape S.binary.circuit) :
    Packing.Tape (F := B) (CompleteSimulation.pivot S) ≃ Packing.Tape (F := B) (CompleteSimulation.pivot S) :=
  Packing.coupling (packingBase S samples base H context original responses binaryCoin)
    pivotOne (packingBase_valid S samples base H context original valid responses binaryCoin)
    (packingDelta S samples base H context responses binaryCoin)

def inner (responses : CompleteHonest.Masks (B := B)) : CompleteHonest.Tape S ≃ GlobalCoins.Public S :=
  GlobalCoins.stages S (binaryStage S samples base H context original responses)
    (packingStage S samples base H context original valid pivotOne responses)

theorem inner_symm (responses : CompleteHonest.Masks (B := B)) (binaryCoin : CircuitTape S.binary.circuit)
    (packingCoin : Packing.Tape (F := B) (CompleteSimulation.pivot S)) :
    (inner S samples base H context original valid pivotOne responses).symm (binaryCoin,packingCoin) =
      { source S samples base H context original responses binaryCoin with
        packing := (packingStage S samples base H context original valid pivotOne
          responses binaryCoin).symm packingCoin } := rfl

theorem recovered_packing (responses : CompleteHonest.Masks (B := B)) (binaryCoin : CircuitTape S.binary.circuit)
    (packingCoin : Packing.Tape (F := B) (CompleteSimulation.pivot S)) :
    let recoveredCoins := (packingStage S samples base H context original valid pivotOne
      responses binaryCoin).symm packingCoin
    let recovered := { source S samples base H context original responses binaryCoin with
      packing := recoveredCoins }
    let inst := CompleteHonest.packingInstance S samples base H (selected responses)
      (simulateCircuit S.binary.circuit binaryCoin) original recovered
    let view := Packing.simulate S.binary.basis (CompleteSimulation.pivot S) packingCoin
    (fun i => (view.1 i).val) = inst.honestU ∧
      view.2 = inst.honestA (packingDelta S samples base H context responses binaryCoin view.1) := by
  dsimp only
  let inst := packingBase S samples base H context original responses binaryCoin
  let delta := packingDelta S samples base H context responses binaryCoin
  let valid' := packingBase_valid S samples base H context original valid responses binaryCoin
  let e := packingStage S samples base H context original valid pivotOne responses binaryCoin
  have view := Packing.honest_view inst pivotOne valid' delta (e.symm packingCoin)
  have apply : Packing.coupling inst pivotOne valid' delta (e.symm packingCoin) = packingCoin :=
    e.apply_symm_apply packingCoin
  rw [apply] at view
  have instance_eq := CompletePacking.packingInstance_change_coins S samples base H (selected responses)
    (simulateCircuit S.binary.circuit binaryCoin) original
    (source S samples base H context original responses binaryCoin) (e.symm packingCoin)
  exact ⟨view.1.trans (congrArg (fun inst => inst.honestU) instance_eq.symm),
    view.2.trans (congrArg (fun inst => inst.honestA
      (delta (Packing.simulate S.binary.basis (CompleteSimulation.pivot S) packingCoin).1)) instance_eq.symm)⟩

theorem inner_view (responses : CompleteHonest.Masks (B := B)) (binaryCoin : CircuitTape S.binary.circuit)
    (packingCoin : Packing.Tape (F := B) (CompleteSimulation.pivot S)) :
    CompleteHonest.runSelected S samples base H
      (CompleteTranscript.step base H (CompleteTranscript.initial context samples.fallback)).2 responses original
      ((inner S samples base H context original valid pivotOne responses).symm (binaryCoin,packingCoin)) =
    (CompleteSimulation.simulate S samples base H context
      (GlobalCoins.coinsEquiv S (responses,binaryCoin,packingCoin))).raw := by
  rw [inner_symm]
  have hb := source_payload S samples base H context original responses binaryCoin
  have hpack := recovered_packing S samples base H context original valid pivotOne
    responses binaryCoin packingCoin
  have hpa := hpack.2
  unfold packingDelta at hpa
  dsimp only [CompleteSimulation.selectedState] at hpa hb hpack
  dsimp only [CompleteHonest.runSelected,CompleteSimulation.simulate,CompleteSimulation.Result.raw,
    GlobalCoins.coinsEquiv,Equiv.coe_fn_mk]
  rw [hb]
  rw [← hpack.1]
  erw [← hpa]
  rfl

variable (coefficients : C → WitnessSelection.Coins B S.binary.Original)

/-- The dedicated masks are recovered only after every selected cell. The
first-round coefficients are sampled before the response. -/
def coupling : (CompleteHonest.Tape S × CompleteHonest.Masks (B := B)) ≃ CompleteSimulation.Coins S :=
  GlobalCoins.selectedEquiv S
    (coefficients (CompleteTranscript.step base H (CompleteTranscript.initial context samples.fallback)).1)
    original (inner S samples base H context original valid pivotOne)

theorem coupling_symm_tape (coins : CompleteSimulation.Coins S) :
    ((coupling S samples base H context original valid pivotOne coefficients).symm coins).1 =
      (inner S samples base H context original valid pivotOne coins.fingerprints).symm
        (coins.binary,coins.packing) := rfl

theorem recovered_view (coins : CompleteSimulation.Coins S) :
    let recovered := (coupling S samples base H context original valid pivotOne coefficients).symm coins
    CompleteHonest.run S samples base H coefficients context original recovered.1 recovered.2 =
      (CompleteSimulation.simulate S samples base H context coins).raw := by
  dsimp only
  have fingerprints := GlobalCoins.recovered_fingerprints S
    (coefficients (CompleteTranscript.step base H (CompleteTranscript.initial context samples.fallback)).1)
    original (inner S samples base H context original valid pivotOne) coins
  have hf : CompleteHonest.responses S
      (coefficients (CompleteTranscript.step base H (CompleteTranscript.initial context samples.fallback)).1)
      original
      ((coupling S samples base H context original valid pivotOne coefficients).symm coins).1
      ((coupling S samples base H context original valid pivotOne coefficients).symm coins).2 =
        coins.fingerprints := fingerprints
  dsimp only [CompleteHonest.run]
  rw [hf]
  rw [coupling_symm_tape]
  exact inner_view S samples base H context original valid pivotOne coins.fingerprints coins.binary coins.packing

theorem coupling_view (tape : CompleteHonest.Tape S) (masks : CompleteHonest.Masks (B := B)) :
    CompleteHonest.run S samples base H coefficients context original tape masks =
      (CompleteSimulation.simulate S samples base H context
        (coupling S samples base H context original valid pivotOne coefficients (tape,masks))).raw := by
  have h := recovered_view S samples base H context original valid pivotOne coefficients
    (coupling S samples base H context original valid pivotOne coefficients (tape,masks))
  rw [(coupling S samples base H context original valid pivotOne coefficients).symm_apply_apply] at h
  exact h

end LfzkV2.Standalone.ZeroKnowledge.Frontend.FullCoupling
