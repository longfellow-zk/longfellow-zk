import LfzkV2.Standalone.Protocol.ExecutionSampler
import LfzkV2.Standalone.ZeroKnowledge.StrandCanonicalHiding
import LfzkV2.Current.ZeroKnowledge.StrandPrivacyBudget

/-! Statistical zero knowledge of the standalone proof (`Current.Mdoc.ZeroKnowledge`
for one field, at one fixed setup and for any certified profile), under one
shared SHA random oracle: an adaptive request chosen by an observer program,
both of its raw query traces (before and after the proof), the complete
canonical proof with authentication and its final seal.

The honest prover runs the actual runtime on the witness `original`; the
simulator `simulate` receives no witness. For every finite raw window
containing the Merkle leaf addresses, with uniform oracle answers on the
window and an arbitrary fixed oracle outside it, the two views are within
`(Q_pre+Q_post)/|nonce|` in statistical distance: at most `2^-128` for at most
`2^128` observer queries. The only premises are the circuit truth `valid` at
every request the observer can return, and the public profile checks
`pivotOne`, `hdeg` and `frontierFits`. -/
noncomputable section
namespace LfzkV2.Standalone.ZeroKnowledge
open LfzkV2.Current LfzkV2.Current.ZeroKnowledge
open LfzkV2.Standalone.ZeroKnowledge.Frontend
open SumcheckV2 TranscriptV2 LigeroFamily
open scoped Classical

variable {c : Standalone.CertifiedProfile} {B : Type} [Field B] [Fintype B] [DecidableEq B] [Algebra (ZMod 2) B]
variable (S : Runtime c B) (hdeg : 2*c.t-1 ≤ c.k) (frontierFits : c.t*(Nat.clog 2 c.n+1) ≤ 2^32-1)
local instance : DecidableEq (Fin c.n) := fun a b => Classical.propDecidable (a = b)
attribute [local instance] StrandCanonicalHiding.columnFintype
  StrandCanonicalHiding.honestCoinsFintype StrandCanonicalHiding.publicCoinsFintype

local notation "Private" => (CompleteHonest.Tape S × CompleteHonest.Masks (B := B)) ×
  Backend.ProfileTape S.openings_lt hdeg S.nodes S.binary.cells
local notation "Public" => CompleteSimulation.Coins S × Backend.ProfileTape S.openings_lt hdeg S.nodes S.binary.cells
local notation "Auxiliary" => (Fin c.n → MerkleNonce) × (Fin c.n → Digest)
local notation "HonestCoins" => Private × Auxiliary
local notation "SimulatorCoins" => Public × Auxiliary
local notation "Output" => CanonicalRuntime.FormatOutput S.binary S.fmt

variable {Context Observed : Type} {preQueries postQueries blocks : ℕ}
local notation "PublicView" => Current.Protocol.Execution.PublicView Context Output Observed
variable (sample : Standalone.Protocol.ExecutionSampler S.protocol blocks)
variable (before : Merkle.RandomOracle.Tree Bytes Digest Context preQueries)
variable (requestOf : Context → S.fmt.Request)
variable (after : Context → Option (CanonicalRuntime.FormatOutput S.binary S.fmt) →
  Merkle.RandomOracle.Tree Bytes Digest Observed postQueries)
variable (original : Context → Fin S.binary.nPrivate → Bool)

/-- Literal honest execution of the runtime prover on the witness. The
auxiliary ghost labels are unused by the honest prover. -/
def honest (coins : HonestCoins) (SHA : Strand.Oracle) : PublicView :=
  StrandCanonicalExecution.rawReal S hdeg frontierFits S.protocol.metadata original sample.sample
    (fun answer => answer .batching) before requestOf after coins SHA

/-- One witness-free simulator, using the same raw oracle as the observer.
It never programs transcript or final-seal answers. -/
def simulate (coins : SimulatorCoins) (SHA : Strand.Oracle) : PublicView :=
  StrandCanonicalExperiments.rawSimulate S hdeg frontierFits S.protocol.metadata sample.sample
    (fun answer => answer .batching) before requestOf after coins SHA

local notation "Real" => honest S hdeg frontierFits sample before requestOf after original
local notation "Sim" => simulate S hdeg frontierFits sample before requestOf after
local notation "Leaves" => StrandCanonicalHiding.leafWindow S
local notation "Epsilon" => (preQueries+postQueries : ℕ) / (Fintype.card MerkleNonce : ℚ)

/-- Contexts the observer program can return under some oracle. Unreachable
branches impose no witness condition. -/
def Reachable (context : Context) : Prop := ∃ SHA : Bytes → Digest, (before.run SHA).1 = context

variable (pivotOne : S.binary.basis (CompleteSimulation.pivot S) = 1)
variable (valid : ∀ context, Reachable before context →
  FrontendCanonicalRows.Valid S (fun _ => original context) (requestOf context))

include pivotOne valid in
/-- Averaging all leaf coordinates at a fixed complementary oracle adds no
privacy loss. -/
theorem fixedComplement (outside : Strand.Oracle) :
    StatClose Epsilon
      (fun coin : HonestCoins × ({raw // raw ∈ Leaves} → Digest) =>
        Real coin.1 (OracleWindow.extend Leaves coin.2 outside))
      (fun coin : SimulatorCoins × ({raw // raw ∈ Leaves} → Digest) =>
        Sim coin.1 (OracleWindow.extend Leaves coin.2 outside)) := by
  let encode := StrandGhostMerkle.Probability.leafEmbedding (StrandCanonicalBackend.indexedCodec S)
    (StrandCanonicalBackend.indexedDecoders S)
  exact StrandLeafWindow.statClose_of_extension encode Real Sim Leaves (subset_refl _) Epsilon
    (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) outside (fun table =>
      StrandCanonicalHiding.raw_fixedComplement S hdeg frontierFits S.protocol.metadata original sample.sample
        (fun answer => answer .batching) before requestOf after pivotOne
        (OracleWindow.extend Leaves table outside) (fun leafTable => valid _ ⟨_,rfl⟩))

include pivotOne valid in
/-- End-to-end statistical privacy of the standalone proof under one shared
SHA random oracle, for every finite raw window containing the leaf
addresses: an adaptive request, both raw observer traces, authentication,
and the complete-proof final seal. -/
theorem statClose (window : Finset Bytes) (contains : Leaves ⊆ window) (fallback : Strand.Oracle) :
    StatClose Epsilon
      (fun coin : HonestCoins × ({raw // raw ∈ window} → Digest) =>
        Real coin.1 (OracleWindow.extend window coin.2 fallback))
      (fun coin : SimulatorCoins × ({raw // raw ∈ window} → Digest) =>
        Sim coin.1 (OracleWindow.extend window coin.2 fallback)) :=
  Probability.changeFintype (SHAOracleWindowProbability.window_statClose Leaves window contains
    (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) fallback Real Sim
    (fun outside => fixedComplement S hdeg frontierFits sample before requestOf after original pivotOne valid outside))

include pivotOne valid in
/-- With at most 2^128 raw observer calls in total, the complete ideal-oracle
view has statistical distance at most 2^-128. This is a statement about the
oracle model, not a numerical claim about concrete SHA-256. -/
theorem statClose_at_query_budget (window : Finset Bytes) (contains : Leaves ⊆ window)
    (fallback : Strand.Oracle) (budget : preQueries+postQueries ≤ 2^128) :
    StatClose (1/(2:ℚ)^128)
      (fun coin : HonestCoins × ({raw // raw ∈ window} → Digest) =>
        Real coin.1 (OracleWindow.extend window coin.2 fallback))
      (fun coin : SimulatorCoins × ({raw // raw ∈ window} → Digest) =>
        Sim coin.1 (OracleWindow.extend window coin.2 fallback)) :=
  (statClose S hdeg frontierFits sample before requestOf after original pivotOne valid window contains
    fallback).mono (StrandPrivacyBudget.at_query_budget preQueries postQueries budget)

end LfzkV2.Standalone.ZeroKnowledge
