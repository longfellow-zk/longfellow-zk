import LfzkV2.Standalone.CanonicalRequest
import LfzkV2.Current.Protocol.Execution
import LfzkV2.Standalone.ZeroKnowledge.FrontendCanonicalRows
import LfzkV2.Standalone.ZeroKnowledge.StrandCanonicalContext
import LfzkV2.Standalone.ZeroKnowledge.StrandCanonicalExecution
import LfzkV2.Standalone.ZeroKnowledge.StrandCanonicalView
import LfzkV2.Current.ZeroKnowledge.StrandLeafOracle

noncomputable section

/-! Honest and public constructions of the complete guarded ghost view
(`Current.ZeroKnowledge.StrandCanonicalExperiments` for one field). These
definitions contain no hiding proof. -/
namespace LfzkV2.Standalone.ZeroKnowledge.StrandCanonicalExperiments
open LfzkV2.Current LfzkV2.Current.ZeroKnowledge
open LfzkV2.Standalone.ZeroKnowledge.Frontend
open SumcheckV2 TranscriptV2
open StrandCanonicalContext
open scoped Classical

variable {c : Standalone.CertifiedProfile} {B : Type} [Field B] [Fintype B] [DecidableEq B] [Algebra (ZMod 2) B]
variable (S : Runtime c B) (hdeg : 2*c.t-1 ≤ c.k) (frontierFits : c.t*(Nat.clog 2 c.n+1) ≤ 2^32-1)
local notation "Request" => S.fmt.Request
local notation "FrontendCoins" => CompleteHonest.Tape S × CompleteHonest.Masks (B := B)
local notation "BackendCoins" => Backend.ProfileTape S.openings_lt hdeg S.nodes S.binary.cells

variable (metadata : S.fmt.RequestMetadata S.protocol.Answer)
variable (originalWitness : S.fmt.Request → Fin S.binary.nPrivate → Bool)
variable {Context Observed : Type} {preQueries postQueries : ℕ}
variable (original : Context → Fin S.binary.nPrivate → Bool)
variable {blocks : ℕ}
variable (roundSampler : S.fmt.Point →
  Merkle.RandomOracle.Tree Strand.Word Strand.Digest (Option S.protocol.Answer) blocks)
variable (batchingSamples : S.protocol.Answer →
  RuntimeVerifier.RawSamples S.binary S.protocol.P (CompleteCanonicalVerifier.publicConfig S))

section Views
variable (SHA : Strand.Oracle)

/-- The public simulator takes only public frontend/backend randomness. Its
completion includes the actual canonical body, authentication, final seal,
and the later raw query/answer trace. -/
def simulatedView (request : Request) (root : Digest) (context : Context) (prior : List (Bytes × Digest))
    (after : Option (CanonicalRuntime.FormatOutput S.binary S.fmt) →
      Merkle.RandomOracle.Tree Bytes Digest Observed postQueries)
    (leaves : Fin c.n → Digest) (nonces : Fin c.n → MerkleNonce)
    (coins : CompleteSimulation.Coins S × BackendCoins) :=
  let front := FrontendCanonicalRows.publicBody S metadata (actualOracle S roundSampler SHA) coins.1 request root
  let response := StrandCanonicalBackend.respond S metadata hdeg roundSampler batchingSamples request front SHA
    coins.2
  StrandCanonicalBackend.fullView S metadata frontierFits roundSampler request context prior after leaves nonces
    front response SHA

def honestView (request : Request) (root : Digest) (context : Context) (prior : List (Bytes × Digest))
    (after : Option (CanonicalRuntime.FormatOutput S.binary S.fmt) →
      Merkle.RandomOracle.Tree Bytes Digest Observed postQueries)
    (leaves : Fin c.n → Digest) (nonces : Fin c.n → MerkleNonce)
    (coins : FrontendCoins × BackendCoins) :=
  let front := FrontendCanonicalRows.honestBody S metadata originalWitness (actualOracle S roundSampler SHA)
    coins.1 request root
  let cells := FrontendCanonicalRows.cells S originalWitness coins.1 request
  let response := StrandCanonicalBackend.respondHonest S metadata hdeg roundSampler batchingSamples request front SHA
    cells coins.2
  StrandCanonicalBackend.fullView S metadata frontierFits roundSampler request context prior after leaves nonces
    front response SHA

end Views

/-! The three complete observer experiments: actual Real, guarded honest
Ghost with independent leaf labels, and the witness-free simulator. Both
ghost constructions check only disclosed leaf addresses. -/
open StrandCanonicalExecution LigeroFamily
local instance : DecidableEq (Fin c.n) := fun a b => Classical.propDecidable (a = b)
local notation "Codec" => StrandCanonicalBackend.indexedCodec S
local notation "Dec" => StrandCanonicalBackend.indexedDecoders S
local notation "Column" => StrandCanonicalBackend.Leaf S
local notation "HonestCoins" => FrontendCoins × BackendCoins
local notation "PublicCoins" => CompleteSimulation.Coins S × BackendCoins

variable (before : Merkle.RandomOracle.Tree Bytes Digest Context preQueries)
variable (requestOf : Context → S.fmt.Request)
variable (after : Context → Option (CanonicalRuntime.FormatOutput S.binary S.fmt) →
  Merkle.RandomOracle.Tree Bytes Digest Observed postQueries)

local notation "Stage" => stage S hdeg frontierFits metadata original roundSampler batchingSamples requestOf after
local notation "Columns" => columns S hdeg original requestOf
local notation "OracleCoins" => StrandGhostMerkle.Probability.Coins c.n MerkleNonce
  ((Fin c.n × MerkleNonce) × Column) Digest
local notation "Lift" => StrandGhostMerkle.Swap.Slice.oracle
  (StrandGhostMerkle.Probability.leafEmbedding Codec Dec)

/-- Actual committed columns determine the root before any frontend or
backend challenge. The prepared stage uses the canonical encoder, and the
later observer sees the complete proof and ordinary oracle answers. -/
def real (outside : Strand.Oracle) (coin : HonestCoins × OracleCoins) :=
  StrandGhostMerkle.Schedule.honest Codec Dec before (Columns coin.1) (Stage coin.1)
    (Lift outside coin.2.2.1) coin.2.1

/-- The only intermediate experiment: independent leaf labels replace the
commitment, while frontend and backend still use the honest private coins. -/
def ghost (outside : Strand.Oracle) (coin : HonestCoins × OracleCoins) :=
  let SHA := Lift outside coin.2.2.1
  let earlier := before.run SHA
  honestView S hdeg frontierFits metadata (fun _ => original earlier.1) roundSampler batchingSamples SHA
    (requestOf earlier.1) (StrandGhostMerkle.Tree.labels Codec SHA coin.2.2.2 1) earlier.1 earlier.2
    (after earlier.1) coin.2.2.2 coin.2.1 coin.1

/-- No witness or honest-cell argument enters the public simulation. Only
disclosed columns are installed, subject to the disclosed-address prior-query
guard. -/
def simulate (outside : Strand.Oracle) (coin : PublicCoins × OracleCoins) :=
  let SHA := Lift outside coin.2.2.1
  let earlier := before.run SHA
  simulatedView S hdeg frontierFits metadata roundSampler batchingSamples SHA (requestOf earlier.1)
    (StrandGhostMerkle.Tree.labels Codec SHA coin.2.2.2 1) earlier.1 earlier.2
    (after earlier.1) coin.2.2.2 coin.2.1 coin.1

local notation "AuxiliaryCoins" => (Fin c.n → MerkleNonce) × (Fin c.n → Digest)
local notation "PublicView" => Current.Protocol.Execution.PublicView Context
  (CanonicalRuntime.FormatOutput S.binary S.fmt) Observed

def rawSimulate (coin : PublicCoins × AuxiliaryCoins) (SHA : Strand.Oracle) : PublicView :=
  let earlier := before.run SHA
  simulatedView S hdeg frontierFits metadata roundSampler batchingSamples SHA (requestOf earlier.1)
    (StrandGhostMerkle.Tree.labels Codec SHA coin.2.2 1) earlier.1 earlier.2
    (after earlier.1) coin.2.2 coin.2.1 coin.1

end LfzkV2.Standalone.ZeroKnowledge.StrandCanonicalExperiments
