import LfzkV2.Standalone.CanonicalRequest
import LfzkV2.Standalone.ZeroKnowledge.StrandCanonicalCommitmentHiding
import LfzkV2.Standalone.ZeroKnowledge.StrandCanonicalExactSimulation
import LfzkV2.Current.ZeroKnowledge.StrandLeafWindow

/-! Privacy assembly (`Current.ZeroKnowledge.StrandCanonicalHiding` for one
field): Real is statistically close to Ghost, which is exactly distributed as
the public simulator. The only error is indexed nonce guessing; raw-oracle
averaging follows the two-hop composition. -/
noncomputable section
namespace LfzkV2.Standalone.ZeroKnowledge.StrandCanonicalHiding
open LfzkV2.Current LfzkV2.Current.ZeroKnowledge
open LfzkV2.Standalone.ZeroKnowledge.Frontend
open SumcheckV2 TranscriptV2 LigeroFamily
open StrandCanonicalExecution StrandCanonicalExperiments
open StrandCanonicalCommitmentHiding StrandCanonicalExactSimulation
open scoped Classical

variable {c : Standalone.CertifiedProfile} {B : Type} [Field B] [Fintype B] [DecidableEq B] [Algebra (ZMod 2) B]
variable (S : Runtime c B) (hdeg : 2*c.t-1 ≤ c.k) (frontierFits : c.t*(Nat.clog 2 c.n+1) ≤ 2^32-1)
local instance : DecidableEq (Fin c.n) := fun a b => Classical.propDecidable (a = b)
local notation "FrontendCoins" => CompleteHonest.Tape S × CompleteHonest.Masks (B := B)
local notation "BackendCoins" => Backend.ProfileTape S.openings_lt hdeg S.nodes S.binary.cells

variable (metadata : S.fmt.RequestMetadata S.protocol.Answer)
variable {Context Observed : Type} {preQueries postQueries : ℕ}
variable (original : Context → Fin S.binary.nPrivate → Bool)
variable {blocks : ℕ}
variable (roundSampler : S.fmt.Point →
  Merkle.RandomOracle.Tree Strand.Word Strand.Digest (Option S.protocol.Answer) blocks)
variable (batchingSamples : S.protocol.Answer →
  RuntimeVerifier.RawSamples S.binary S.protocol.P (CompleteCanonicalVerifier.publicConfig S))

local notation "Codec" => StrandCanonicalBackend.indexedCodec S
local notation "Dec" => StrandCanonicalBackend.indexedDecoders S
local notation "Column" => StrandCanonicalBackend.Leaf S
local notation "ToLeaf" => StrandCanonicalBackend.leafEquiv S
local notation "HonestCoins" => FrontendCoins × BackendCoins
local notation "PublicCoins" => CompleteSimulation.Coins S × BackendCoins

variable (before : Merkle.RandomOracle.Tree Bytes Digest Context preQueries)
variable (requestOf : Context → S.fmt.Request)
variable (after : Context → Option (CanonicalRuntime.FormatOutput S.binary S.fmt) →
  Merkle.RandomOracle.Tree Bytes Digest Observed postQueries)

local notation "OracleCoins" => StrandGhostMerkle.Probability.Coins c.n MerkleNonce
  ((Fin c.n × MerkleNonce) × Column) Digest
local notation "Lift" => StrandGhostMerkle.Swap.Slice.oracle
  (StrandGhostMerkle.Probability.leafEmbedding Codec Dec)
local notation "LeafInput" => (Fin c.n × MerkleNonce) × Column

local instance columnFintype : Fintype Column :=
  Fintype.ofEquiv (StrandCanonicalBackend.PhysicalColumn S) ToLeaf
local instance honestCoinsFintype : Fintype HonestCoins := Fintype.ofFinite _
local instance publicCoinsFintype : Fintype PublicCoins := Fintype.ofFinite _

local notation "Real" => real S hdeg frontierFits metadata original roundSampler batchingSamples before requestOf after
local notation "Simulate" => simulate S hdeg frontierFits metadata roundSampler batchingSamples before requestOf after

variable (pivotOne : S.binary.basis (CompleteSimulation.pivot S) = 1)

include pivotOne in
/-- Complete canonical-view privacy in the fixed-configuration leaf-oracle
game. Witness validity derives the backend truth needed by the exact coin
change; callers supply no execution or simulation certificate. The only
statistical loss is guessing a fresh committed nonce in the prior/later view. -/
theorem statClose (outside : Strand.Oracle)
    (valid : ∀ table : LeafInput → Digest, FrontendCanonicalRows.Valid S
      (fun _ => original (before.run (Lift outside table)).1) (requestOf (before.run (Lift outside table)).1)) :
    StatClose ((preQueries + postQueries : ℕ) / (Fintype.card MerkleNonce : ℚ))
      (Real outside) (Simulate outside) := by
  have commitmentLaw := commitment_hiding S hdeg frontierFits metadata original roundSampler batchingSamples
    before requestOf after outside
  have exactView := exact_simulation S hdeg frontierFits metadata original roundSampler batchingSamples
    before requestOf after pivotOne outside valid
  simpa only [add_zero] using commitmentLaw.trans exactView

local notation "AuxiliaryCoins" => (Fin c.n → MerkleNonce) × (Fin c.n → Digest)
local notation "RawReal" => rawReal S hdeg frontierFits metadata original roundSampler batchingSamples before
  requestOf after
local notation "RawSimulate" => rawSimulate S hdeg frontierFits metadata roundSampler batchingSamples before
  requestOf after

def leafWindow : Finset Bytes :=
  StrandLeafWindow.window (StrandGhostMerkle.Probability.leafEmbedding Codec Dec)

include pivotOne in
theorem raw_fixedComplement (outside : Strand.Oracle)
    (valid : ∀ table : LeafInput → Digest, FrontendCanonicalRows.Valid S
      (fun _ => original (before.run (Lift outside table)).1) (requestOf (before.run (Lift outside table)).1)) :
    StatClose ((preQueries + postQueries : ℕ) / (Fintype.card MerkleNonce : ℚ))
      (fun coin : (HonestCoins × AuxiliaryCoins) × (LeafInput → Digest) => RawReal coin.1 (Lift outside coin.2))
      (fun coin : (PublicCoins × AuxiliaryCoins) × (LeafInput → Digest) =>
        RawSimulate coin.1 (Lift outside coin.2)) := by
  let exchange (R : Type) : ((R × AuxiliaryCoins) × (LeafInput → Digest)) ≃ R × OracleCoins :=
    { toFun := fun coin => (coin.1.1,coin.1.2.1,coin.2,coin.1.2.2)
      invFun := fun coin => ((coin.1,coin.2.1,coin.2.2.2),coin.2.2.1)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact Probability.changeFintype (statClose_reindex (exchange HonestCoins) (exchange PublicCoins)
    (fun _ => rfl) (fun _ => rfl)
    (statClose S hdeg frontierFits metadata original roundSampler batchingSamples before requestOf after
      pivotOne outside valid))

end LfzkV2.Standalone.ZeroKnowledge.StrandCanonicalHiding
