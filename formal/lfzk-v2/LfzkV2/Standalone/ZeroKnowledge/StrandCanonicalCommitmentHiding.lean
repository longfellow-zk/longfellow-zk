import LfzkV2.Standalone.CanonicalRequest
import LfzkV2.Standalone.ZeroKnowledge.StrandCanonicalExperiments
import LfzkV2.Current.ZeroKnowledge.ProbabilityInstances
import LfzkV2.Current.ZeroKnowledge.StrandGhostMerkleSlice

/-! The statistical Real-to-Ghost hop
(`Current.ZeroKnowledge.StrandCanonicalCommitmentHiding` for one field). The
analysis swaps all actual leaf addresses; the guarded ghost installs only
disclosed leaves. No algebraic coin-change proof is imported. -/
noncomputable section
namespace LfzkV2.Standalone.ZeroKnowledge.StrandCanonicalCommitmentHiding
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

local notation "Front" => frontend S metadata original roundSampler
local notation "Response" => response S hdeg metadata original roundSampler batchingSamples
local notation "Stage" => stage S hdeg frontierFits metadata original roundSampler batchingSamples requestOf after
local notation "Columns" => columns S hdeg original requestOf
local notation "OracleCoins" => StrandGhostMerkle.Probability.Coins c.n MerkleNonce
  ((Fin c.n × MerkleNonce) × Column) Digest
local notation "Lift" => StrandGhostMerkle.Swap.Slice.oracle
  (StrandGhostMerkle.Probability.leafEmbedding Codec Dec)

local instance columnFintype : Fintype Column :=
  Fintype.ofEquiv (StrandCanonicalBackend.PhysicalColumn S) ToLeaf
local instance honestCoinsFintype : Fintype HonestCoins := Fintype.ofFinite _
local instance publicCoinsFintype : Fintype PublicCoins := Fintype.ofFinite _

local notation "Real" => real S hdeg frontierFits metadata original roundSampler batchingSamples before requestOf after
local notation "Ghost" => ghost S hdeg frontierFits metadata original roundSampler batchingSamples before requestOf after
local notation "Disclosed" => StrandCanonicalBackend.disclosed S metadata frontierFits roundSampler
local notation "Abort" => fun context => Merkle.RandomOracle.Tree.map (after context none)
  (fun observed => (none,observed))

/-- The generic hiding experiment is the concrete ghost-commitment view
already used by the exact frontend/backend coupling. -/
theorem ghost_eq (coins : HonestCoins) (SHA : Strand.Oracle)
    (leaves : Fin c.n → Digest) (nonces : Fin c.n → MerkleNonce) :
    StrandGhostMerkle.Schedule.simulate Codec Dec before (Columns coins) (Stage coins) Abort SHA leaves
        (fun index => nonces index.val) =
      honestView S hdeg frontierFits metadata (fun _ => original (before.run SHA).1)
        roundSampler batchingSamples SHA (requestOf (before.run SHA).1)
        (StrandGhostMerkle.Tree.labels Codec SHA leaves 1) (before.run SHA).1 (before.run SHA).2
        (after (before.run SHA).1) leaves nonces coins := by
  let context := (before.run SHA).1
  let root := StrandGhostMerkle.Tree.labels Codec SHA leaves 1
  have restricted : Disclosed (requestOf context) (Front coins.1 context (requestOf context) root SHA)
      (Response coins context (requestOf context) root SHA) SHA (after context) =
      fun index => Columns coins context index.val := by
    exact StrandCanonicalBackend.disclosed_respondHonest S metadata frontierFits roundSampler hdeg batchingSamples
      (requestOf context) (Front coins.1 context (requestOf context) root SHA) SHA
      (FrontendCanonicalRows.cells S (fun _ => original context) coins.1 (requestOf context)) coins.2 (after context)
  dsimp only [StrandGhostMerkle.Schedule.simulate,StrandGhostMerkle.Schedule.prepared]
  rw [stage_eq S hdeg frontierFits metadata original roundSampler batchingSamples requestOf after coins
    (before.run SHA).1 SHA (StrandGhostMerkle.Tree.labels Codec SHA leaves 1)]
  rw [← restricted]
  exact StrandCanonicalBackend.complete_prepared S metadata frontierFits roundSampler (requestOf context)
    (Front coins.1 context (requestOf context) root SHA) (Response coins context (requestOf context) root SHA)
    SHA context (before.run SHA).2 (after context) leaves nonces

/-- One statistical hop, with both complete raw observer traces retained.
The fresh nonce space has 256 bits; there is no factor for column count and
no transcript programming or digest-collision assumption. -/
theorem commitment_hiding (outside : Strand.Oracle) :
    StatClose ((preQueries + postQueries : ℕ) / (Fintype.card MerkleNonce : ℚ))
      (Real outside) (Ghost outside) := by
  have nonnegative : (0 : ℚ) ≤ (preQueries + postQueries : ℕ) / (Fintype.card MerkleNonce : ℚ) :=
    div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have separated : ∀ index children salt message,
      (Codec).nodeEnc index children ≠ (Codec).leafEnc (salt,message) := by
    intro index children salt message
    exact Ne.symm (MerkleWireCodec.role_ranges_disjoint _ _ _ _ _ index (salt,message) children)
  have mixed := statClose_mix nonnegative
    (fun coins : HonestCoins => fun oracleCoins : OracleCoins =>
      StrandGhostMerkle.Schedule.honest Codec Dec before (Columns coins) (Stage coins)
        (Lift outside oracleCoins.2.1) oracleCoins.1)
    (fun coins : HonestCoins => fun oracleCoins : OracleCoins =>
      StrandGhostMerkle.Schedule.simulate Codec Dec before (Columns coins) (Stage coins) Abort
        (Lift outside oracleCoins.2.1) oracleCoins.2.2 (fun index => oracleCoins.1 index.val))
    (fun coins => Probability.changeFintype (StrandGhostMerkle.Probability.statistical_hiding_slice
      (Salt := MerkleNonce) (Message := Column) (Digest := Digest) (Raw := Bytes) Codec Dec before
      (Columns coins) (Stage coins) Abort separated outside))
  apply statClose_reindex (Equiv.refl (HonestCoins × OracleCoins))
    (Equiv.refl (HonestCoins × OracleCoins)) (fun _ => rfl) _ mixed
  intro coin
  exact (ghost_eq S hdeg frontierFits metadata original roundSampler batchingSamples before requestOf after
    coin.1 (Lift outside coin.2.2.1) coin.2.2.2 coin.2.1).symm

end LfzkV2.Standalone.ZeroKnowledge.StrandCanonicalCommitmentHiding
