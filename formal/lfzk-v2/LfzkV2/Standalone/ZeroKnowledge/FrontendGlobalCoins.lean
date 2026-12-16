import LfzkV2.Current.ZeroKnowledge.FrontendSelection
import LfzkV2.Standalone.ZeroKnowledge.CompleteFrontend

/-! The whole frontend's independent coins, with the dedicated fingerprint
masks separated from all cells they select
(`Current.ZeroKnowledge.Frontend.GlobalCoins` for one field). A single
triangular inverse first recovers every later pad and then recovers the pair
of selector masks. No independence between the early responses and later
cells is assumed.

The inner stage equivalence is instantiated by the concrete frontend
coupling. This module supplies only the finite product bookkeeping and the
exact fingerprint identities needed by that composition. -/
noncomputable section
namespace LfzkV2.Standalone.ZeroKnowledge.Frontend.GlobalCoins
open LfzkV2.Current hiding LayerPayload
open LfzkV2.Current.ZeroKnowledge LfzkV2.Current.ZeroKnowledge.Frontend
open SumcheckV2
open scoped Classical

variable {c : Standalone.CertifiedProfile} {B : Type} [Field B] [Fintype B] [DecidableEq B] [Algebra (ZMod 2) B]
variable (S : Runtime c B)

abbrev Public := CircuitTape S.binary.circuit × Packing.Tape (F := B) (CompleteSimulation.pivot S)

def tapeEquiv : CompleteHonest.Tape S ≃ Public S where
  toFun coins := (coins.binary,coins.packing)
  invFun coins := { binary := coins.1, packing := coins.2 }
  left_inv _ := rfl
  right_inv _ := rfl

def coinsEquiv : (CompleteHonest.Masks (B := B) × Public S) ≃ CompleteSimulation.Coins S where
  toFun coins := { fingerprints := coins.1, binary := coins.2.1, packing := coins.2.2 }
  invFun coins := (coins.fingerprints,coins.binary,coins.packing)
  left_inv _ := rfl
  right_inv _ := rfl

instance : Fintype (CompleteHonest.Tape S) :=
  Fintype.ofEquiv (Public S) (tapeEquiv S).symm

instance : Fintype (CompleteSimulation.Coins S) :=
  Fintype.ofEquiv (CompleteHonest.Masks (B := B) × Public S) (coinsEquiv S)

/-- The packing change sees only the already selected binary payload. -/
def stages
    (binaryStage : CircuitTape S.binary.circuit ≃ CircuitTape S.binary.circuit)
    (packingStage : CircuitTape S.binary.circuit →
      Packing.Tape (F := B) (CompleteSimulation.pivot S) ≃ Packing.Tape (F := B) (CompleteSimulation.pivot S)) :
    CompleteHonest.Tape S ≃ Public S :=
  (tapeEquiv S).trans
    ((Equiv.prodCongr binaryStage (Equiv.refl _)).trans
      (Equiv.prodCongrRight fun binaryCoin => packingStage binaryCoin))

variable (coefficients : WitnessSelection.Coins B S.binary.Original)
variable (original : Fin S.binary.nPrivate → Bool)

/-- Dedicated selector cells have coefficient one in their own equation;
the selected data function contains every other original frontend cell. -/
def selectedEquiv (inner : CompleteHonest.Masks (B := B) → CompleteHonest.Tape S ≃ Public S) :
    (CompleteHonest.Tape S × CompleteHonest.Masks (B := B)) ≃ CompleteSimulation.Coins S :=
  (responsePayloadEquiv (fun tape => WitnessSelection.maskTranslation coefficients
    (CompleteHonest.binaryCandidate S original tape (0,0)).1) inner).trans (coinsEquiv S)

theorem selected_fingerprints
    (inner : CompleteHonest.Masks (B := B) → CompleteHonest.Tape S ≃ Public S)
    (tape : CompleteHonest.Tape S) (masks : CompleteHonest.Masks (B := B)) :
    (selectedEquiv S coefficients original inner (tape,masks)).fingerprints =
      CompleteHonest.responses S coefficients original tape masks := rfl

theorem recovered_fingerprints
    (inner : CompleteHonest.Masks (B := B) → CompleteHonest.Tape S ≃ Public S)
    (coins : CompleteSimulation.Coins S) :
    let recovered := (selectedEquiv S coefficients original inner).symm coins
    CompleteHonest.responses S coefficients original recovered.1 recovered.2 = coins.fingerprints := by
  dsimp only
  rw [← selected_fingerprints S coefficients original inner]
  exact congrArg CompleteSimulation.Coins.fingerprints
    ((selectedEquiv S coefficients original inner).apply_symm_apply coins)

end LfzkV2.Standalone.ZeroKnowledge.Frontend.GlobalCoins
