import LfzkV2.Standalone.ZeroKnowledge.StrandCanonicalFullCoupling
import LfzkV2.Current.ZeroKnowledge.ProbabilityInstances
import LfzkV2.Current.ZeroKnowledge.StrandGhostMerkleSlice

/-! The ghost and the witness-free simulator are equal in distribution
(`Current.ZeroKnowledge.StrandCanonicalExactSimulation` for one field). Only
prover coins change; the oracle table and all nonce/label coordinates are
fixed. -/
noncomputable section
namespace LfzkV2.Standalone.ZeroKnowledge.StrandCanonicalExactSimulation
open LfzkV2.Current LfzkV2.Current.ZeroKnowledge
open LfzkV2.Standalone.ZeroKnowledge.Frontend
open SumcheckV2 TranscriptV2 LigeroFamily
open StrandCanonicalExecution StrandCanonicalExperiments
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

local notation "Ghost" => ghost S hdeg frontierFits metadata original roundSampler batchingSamples before requestOf after
local notation "Simulate" => simulate S hdeg frontierFits metadata roundSampler batchingSamples before requestOf after

variable (pivotOne : S.binary.basis (CompleteSimulation.pivot S) = 1)

/-- The triangular joint coin change, with the oracle table and all
nonce/label coordinates fixed. -/
def simulationEquiv (outside : Strand.Oracle)
    (valid : ∀ table : LeafInput → Digest, FrontendCanonicalRows.Valid S
      (fun _ => original (before.run (Lift outside table)).1) (requestOf (before.run (Lift outside table)).1)) :
    (HonestCoins × OracleCoins) ≃ (PublicCoins × OracleCoins) :=
  Equiv.prodCongrLeft fun oracleCoins : OracleCoins =>
    let SHA := Lift outside oracleCoins.2.1
    let earlier := before.run SHA
    StrandCanonicalFullCoupling.coupling S hdeg metadata (fun _ => original earlier.1) roundSampler batchingSamples
      SHA pivotOne (requestOf earlier.1) (StrandGhostMerkle.Tree.labels Codec SHA oracleCoins.2.2 1)
      (valid oracleCoins.2.1)

local notation "SimulationEquiv" => simulationEquiv S hdeg metadata original roundSampler batchingSamples before
  requestOf pivotOne

/-- Pointwise equality after changing only prover coins. This includes the
guard and every failure outcome. -/
theorem ghost_simulator_view (outside : Strand.Oracle)
    (valid : ∀ table : LeafInput → Digest, FrontendCanonicalRows.Valid S
      (fun _ => original (before.run (Lift outside table)).1) (requestOf (before.run (Lift outside table)).1))
    (coin : HonestCoins × OracleCoins) :
    Ghost outside coin = Simulate outside (SimulationEquiv outside valid coin) := by
  exact (StrandCanonicalFullCoupling.complete_view S hdeg frontierFits metadata
    (fun _ => original (before.run (Lift outside coin.2.2.1)).1)
    roundSampler batchingSamples (Lift outside coin.2.2.1) pivotOne
    (requestOf (before.run (Lift outside coin.2.2.1)).1)
    (StrandGhostMerkle.Tree.labels Codec (Lift outside coin.2.2.1) coin.2.2.2 1)
    (before.run (Lift outside coin.2.2.1)).1 (before.run (Lift outside coin.2.2.1)).2
    (after (before.run (Lift outside coin.2.2.1)).1) coin.2.2.2 coin.2.1
    (valid coin.2.2.1) coin.1).symm

include pivotOne in
/-- The ghost and witness-free simulator have exactly the same complete-view
distribution. -/
theorem ghost_sameDistribution (outside : Strand.Oracle)
    (valid : ∀ table : LeafInput → Digest, FrontendCanonicalRows.Valid S
      (fun _ => original (before.run (Lift outside table)).1) (requestOf (before.run (Lift outside table)).1)) :
    LigeroFamily.SameDistribution (Ghost outside) (Simulate outside) := by
  apply LigeroFamily.sameDistribution_of_equiv (SimulationEquiv outside valid)
  intro coin
  exact ghost_simulator_view S hdeg frontierFits metadata original roundSampler batchingSamples before requestOf
    after pivotOne outside valid coin

include pivotOne in
/-- Compatibility form of the exact ghost equivalence for statistical
composition. -/
theorem exact_simulation (outside : Strand.Oracle)
    (valid : ∀ table : LeafInput → Digest, FrontendCanonicalRows.Valid S
      (fun _ => original (before.run (Lift outside table)).1) (requestOf (before.run (Lift outside table)).1)) :
    StatClose 0 (Ghost outside) (Simulate outside) := by
  apply statClose_zero_of_equiv (SimulationEquiv outside valid)
  intro coin
  exact ghost_simulator_view S hdeg frontierFits metadata original roundSampler batchingSamples before requestOf
    after pivotOne outside valid coin

end LfzkV2.Standalone.ZeroKnowledge.StrandCanonicalExactSimulation
