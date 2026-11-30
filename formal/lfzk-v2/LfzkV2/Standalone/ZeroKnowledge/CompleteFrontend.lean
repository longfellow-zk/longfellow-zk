import LfzkV2.Layered.Prover
import LfzkV2.Current.ZeroKnowledge.FrontendPacking
import LfzkV2.Current.ZeroKnowledge.FrontendPackingCells
import LfzkV2.Current.ZeroKnowledge.FrontendCompleteShape
import LfzkV2.Standalone.ZeroKnowledge.FrontendCompleteWire
import LfzkV2.Standalone.Runtime

/-! The complete standalone frontend, public and honest
(`Current.ZeroKnowledge.CompleteCanonicalPublic`, `FrontendCompleteSimulation`,
`CompleteFrontendSetup`, `FrontendCompletePayload` and `FrontendCompleteHonest`
for one field). There is no prime frontend, conversion or advice: a proof
writes the fingerprint responses, the binary sumcheck messages and the
packing response. All challenges come from the actual chained state; the
simulator takes no witness. -/
noncomputable section
namespace LfzkV2.Standalone.ZeroKnowledge
open LfzkV2.Current LfzkV2.Current.ZeroKnowledge LfzkV2.Current.ZeroKnowledge.Frontend
open Standalone.ApplicationSetup SumcheckV2
open Current.Application (FieldBackend)
open scoped Classical

variable {c : Standalone.CertifiedProfile} {B : Type} [Field B] [Fintype B] [DecidableEq B] [Algebra (ZMod 2) B]
variable (S : Runtime c B)

instance answerFintype : Fintype S.protocol.Answer := by
  dsimp only [Protocol.Setup.Answer,IdealRuntime.Answer,IdealSamples.Answer]
  infer_instance

namespace CompleteCanonicalVerifier

/-- The runtime configuration with the format's wire callbacks. -/
def publicConfig := CanonicalRuntime.wirePublic S.binary S.protocol.P S.fmt S.protocol.cfg

instance leafInhabited : Inhabited (RuntimeVerifier.Family S.binary S.protocol.P (publicConfig S)).Leaf :=
  ⟨MerkleWireCodec.physicalLeafEquiv _ (fun _ => 0)⟩

end CompleteCanonicalVerifier

namespace Frontend.CompleteSimulation
variable {Key Base C : Type}

abbrev State := Frontend.CompleteTranscript.State S.g B Key Base C
abbrev Fresh := ProtocolWrites.Fresh S.g B
abbrev Point := Frontend.CompleteTranscript.Point (g := S.g) (F' := B)
  (Authentication := OpeningBody.Authentication S.g) (Key := Key) (Base := Base)
abbrev BaseWriter := (i : Fin S.g.roles.length) → (Fin (i.val+1) → Fresh S) → (Fin i.val → C) → Base

/-- The packing simulator's pivot coordinate. -/
def pivot : Fin S.binary.degree := ⟨0,by have := S.binary.degree_gt; omega⟩

theorem degree_pos : 0 < S.binary.degree := by have := S.binary.degree_gt; omega

/-- The public frontend coins: both fingerprint responses, every masked
sumcheck message and the packing response. -/
structure Coins where
  fingerprints : B × B
  binary : CircuitTape S.binary.circuit
  packing : Packing.Tape (F := B) (pivot S)

/-- The frontend's challenge readers. -/
structure Samples (B C : Type) [Field B] where
  binary : C → ℕ → B
  binaryNonzero : C → Linear.TerminalSampling.Nonzero B
  fallback : C

structure Result (Key Base C : Type) where
  fingerprints : B × B
  binaryPayload : Layered.Replay.Payload S.binary.circuit
  packing : Packing.Payload (ZMod 2) B (Fin S.binary.degree)
  delta : Fin S.binary.degree → B
  state : State S (Key := Key) (Base := Base) (C := C)

/-- A wire-facing view also represents rejected honest attempts. In that
view U has no presumed trace property; simulation proves its trace check. -/
structure RawResult (Key Base C : Type) where
  fingerprints : B × B
  binaryPayload : Layered.Replay.Payload S.binary.circuit
  packing : (Fin S.binary.degree → B) × B
  delta : Fin S.binary.degree → B
  state : State S (Key := Key) (Base := Base) (C := C)

def Result.raw (result : Result S Key Base C) : RawResult S Key Base C :=
  { fingerprints := result.fingerprints
    binaryPayload := result.binaryPayload
    packing := (fun i => (result.packing.1 i).val,result.packing.2)
    delta := result.delta
    state := result.state }

variable (samples : Samples B C)
variable (base : BaseWriter S (Base := Base) (C := C))
variable (H : Point S (Key := Key) (Base := Base) → Digest × C)

def selectedState (context : Key) (fingerprints : B × B) : State S (Key := Key) (Base := Base) (C := C) :=
  let first := Frontend.CompleteTranscript.step base H (Frontend.CompleteTranscript.initial context samples.fallback)
  Frontend.CompleteTranscript.bind first.2 fun writes => { writes with fingerprints := some fingerprints }

def reader := Frontend.CompleteTranscript.reader (Equiv.refl B) samples.binary samples.binaryNonzero base H

def binaryReplay (start : State S (Key := Key) (Base := Base) (C := C))
    (payload : Layered.Replay.Payload S.binary.circuit) :
    Layered.Circuit.Setup (Fin S.binary.pads) S.binary.circuit × State S (Key := Key) (Base := Base) (C := C) :=
  readSetup (reader S samples base H) S.plan S.binary.padPlan payload start false

def simulate (context : Key) (coins : Coins S) : Result S Key Base C :=
  let selected := selectedState S samples base H context coins.fingerprints
  let binaryRead := binaryReplay S samples base H selected (simulateCircuit S.binary.circuit coins.binary)
  let packing := Packing.simulate S.binary.basis (pivot S) coins.packing
  let packingState := Frontend.CompleteTranscript.bind binaryRead.2 fun writes =>
    { writes with packingU := some (fun i => (packing.1 i).val) }
  let packed := Frontend.CompleteTranscript.step base H packingState
  let finished := Frontend.CompleteTranscript.bind packed.2 fun writes => { writes with packingA := some packing.2 }
  { fingerprints := coins.fingerprints
    binaryPayload := simulateCircuit S.binary.circuit coins.binary
    packing := packing
    delta := fun i => samples.binary packed.1 i.val
    state := finished }

end Frontend.CompleteSimulation

namespace CompleteSimulator
variable {C : Type}
variable (metadata : S.fmt.RequestMetadata C)

/-- The runtime's frontend challenge readers. -/
def samples (cfg : RuntimeVerifier.Public (g := S.g) S.binary S.protocol.P (F' := B)
    (Base := S.fmt.Base) (Key := S.fmt.Key) (C := C) (Salt := Fin c.n × MerkleNonce)) :
    Frontend.CompleteSimulation.Samples B C where
  binary := cfg.binaryDecode
  binaryNonzero := cfg.binaryNonzero
  fallback := cfg.fallback

/-- The public prefix writer: the format's node encoder for the request and
the committed root. -/
def base (cfg : RuntimeVerifier.Public (g := S.g) S.binary S.protocol.P (F' := B)
    (Base := S.fmt.Base) (Key := S.fmt.Key) (C := C) (Salt := Fin c.n × MerkleNonce))
    (request : S.fmt.Request) (root : Digest) :
    Frontend.CompleteSimulation.BaseWriter S (Base := S.fmt.Base) (C := C) :=
  S.fmt.node (CanonicalRuntime.binaryRequest S.binary S.protocol.P S.fmt cfg rfl) metadata request root

end CompleteSimulator

namespace Frontend.CompleteHonest
variable {Key Base C : Type}

/-- Honest source coins: the binary sumcheck masks and the packing masks. -/
structure Tape where
  binary : CircuitTape S.binary.circuit
  packing : Packing.Tape (F := B) (Frontend.CompleteSimulation.pivot S)

abbrev Masks := B × B

def binaryPads (tape : CircuitTape S.binary.circuit) : Fin S.binary.pads → B :=
  circuitPadValues S.binary.circuit tape

/-- The binary input array `[public | committed]` for committed bits; there
are no virtual inputs. -/
def arrayOf (bits : Fin S.binary.nPrivate → Bool) : Cube S.binary.input → B :=
  LfzkV2.virtualInputs S.binary.inputIndex S.binary.setup.virtualIndex
    (Current.Adapter.Circuit.bitValue ∘ S.binary.publicBits)
    (Current.Adapter.Circuit.bitValue ∘ bits) S.binary.setup.virtualInputs

def binaryCells (original : Fin S.binary.nPrivate → Bool) (tape : Tape S) (selection : Fin 2 → B) :
    Fin (S.binary.cells+2) → B :=
  PackingCells.values (Frontend.CompleteSimulation.degree_pos S)
    (PackingCells.packedWords S.binary.basis original)
    ((PackingCells.freeMaskEquiv (Frontend.CompleteSimulation.degree_pos S)).symm tape.packing.1)
    tape.packing.2 (binaryPads S tape.binary) selection

def binaryCandidate (original : Fin S.binary.nPrivate → Bool) (tape : Tape S) (masks : B × B) :
    WitnessSelection.Candidate B S.binary.Original :=
  (fun i => binaryCells S original tape 0 (CellLayout.selected S.binary.cells (.inl i)),masks)

def responses (coefficients : WitnessSelection.Coins B S.binary.Original)
    (original : Fin S.binary.nPrivate → Bool) (tape : Tape S) (masks : Masks (B := B)) : B × B :=
  WitnessSelection.fingerprint (F := B) coefficients (binaryCandidate S original tape masks)

theorem binaryCells_original (original : Fin S.binary.nPrivate → Bool) (tape : Tape S)
    (first second : Fin 2 → B) (i : S.binary.Original) :
    binaryCells S original tape first (CellLayout.selected S.binary.cells (.inl i)) =
      binaryCells S original tape second (CellLayout.selected S.binary.cells (.inl i)) := by
  change Fin.append _ first (Fin.castAdd 2 i) = Fin.append _ second (Fin.castAdd 2 i)
  rw [Fin.append_left,Fin.append_left]

theorem binaryCandidate_project (original : Fin S.binary.nPrivate → Bool) (tape : Tape S)
    (masks : B × B) :
    FingerprintRows.project (fun i => CellLayout.selected S.binary.cells (.inl i))
      (fun i => CellLayout.selected S.binary.cells (.inr i))
      (binaryCells S original tape ((finTwoArrowEquiv B).symm masks)) =
        binaryCandidate S original tape masks := by
  apply Prod.ext
  · funext i
    exact binaryCells_original S original tape _ _ i
  · apply Prod.ext <;> apply PackingCells.selection_value

variable (samples : Frontend.CompleteSimulation.Samples B C)
variable (base : Frontend.CompleteSimulation.BaseWriter S (Base := Base) (C := C))
variable (H : Frontend.CompleteSimulation.Point S (Key := Key) (Base := Base) → Digest × C)

/-- The honest message tape for an actual input array. -/
def binaryMessageEquiv (selected : Frontend.CompleteSimulation.State S (Key := Key) (Base := Base) (C := C))
    (inputs : Cube S.binary.input → B) :
    CircuitTape S.binary.circuit ≃ Layered.Replay.Payload S.binary.circuit :=
  circuitEquiv (Frontend.CompleteSimulation.reader S samples base H) S.plan inputs 0 selected

def packingInstanceFromRead (payload : Layered.Replay.Payload S.binary.circuit)
    (setup : Layered.Circuit.Setup (Fin S.binary.pads) S.binary.circuit)
    (original : Fin S.binary.nPrivate → Bool) (tape : Tape S) :
    DualPacking.ArtinSchreier.Instance (ZMod 2) B (Fin S.binary.degree) (Fin S.binary.words) :=
  let circuit := S.binary.circuit
  let messages := messagesFromSetup circuit setup payload
  let constraints := (Linear.buildConstraints (circuit.proof messages 0)).getD ⟨[],zeroClaim⟩
  let weights := circuit.inputWeights messages 0
  let source := PackingCells.source S.binary.degree_gt S.binary.capacity S.binary.basis constraints.inputClaim
    (substitutedPublicWeights (fun i => weights (S.binary.inputIndex (.inl i)))
      (fun v => weights (S.binary.setup.virtualIndex v)))
    (substitutedPublicInputs (Current.Adapter.Circuit.bitValue ∘ S.binary.publicBits) S.binary.setup.virtualInputs)
    (substitutedPrivateWeights (fun i => weights (S.binary.inputIndex (.inr i)))
      (fun v => weights (S.binary.setup.virtualIndex v)) S.binary.setup.virtualInputs)
  source.realize (binaryCells S original tape 0)

/-- The honest packing instance after the binary replay from `selected`. -/
def packingInstance (selected : Frontend.CompleteSimulation.State S (Key := Key) (Base := Base) (C := C))
    (payload : Layered.Replay.Payload S.binary.circuit)
    (original : Fin S.binary.nPrivate → Bool) (tape : Tape S) :
    DualPacking.ArtinSchreier.Instance (ZMod 2) B (Fin S.binary.degree) (Fin S.binary.words) :=
  packingInstanceFromRead S payload
    (Frontend.CompleteSimulation.binaryReplay S samples base H selected payload).1 original tape

def runSelected (firstState : Frontend.CompleteSimulation.State S (Key := Key) (Base := Base) (C := C))
    (fingerprints : Masks (B := B)) (original : Fin S.binary.nPrivate → Bool) (tape : Tape S) :
    Frontend.CompleteSimulation.RawResult S Key Base C :=
  let selected := Frontend.CompleteTranscript.bind firstState fun writes =>
    { writes with fingerprints := some fingerprints }
  let binaryPayload := binaryMessageEquiv S samples base H selected (arrayOf S original) tape.binary
  let read := Frontend.CompleteSimulation.binaryReplay S samples base H selected binaryPayload
  let inst := packingInstance S samples base H selected binaryPayload original tape
  let packingState := Frontend.CompleteTranscript.bind read.2 fun writes =>
    { writes with packingU := some inst.honestU }
  let packed := Frontend.CompleteTranscript.step base H packingState
  let delta := fun i => samples.binary packed.1 i.val
  let a := inst.honestA delta
  let finished := Frontend.CompleteTranscript.bind packed.2 fun writes => { writes with packingA := some a }
  { fingerprints := fingerprints
    binaryPayload := binaryPayload
    packing := (inst.honestU,a)
    delta := delta
    state := finished }

def run (coefficients : C → WitnessSelection.Coins B S.binary.Original)
    (context : Key) (original : Fin S.binary.nPrivate → Bool) (tape : Tape S) (masks : Masks (B := B)) :
    Frontend.CompleteSimulation.RawResult S Key Base C :=
  let first := Frontend.CompleteTranscript.step base H (Frontend.CompleteTranscript.initial context samples.fallback)
  let fingerprints := responses S (coefficients first.1) original tape masks
  runSelected S samples base H first.2 fingerprints original tape

end Frontend.CompleteHonest
end LfzkV2.Standalone.ZeroKnowledge
