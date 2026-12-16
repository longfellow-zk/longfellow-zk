import LfzkV2.Standalone.CanonicalRequest
import LfzkV2.Current.Protocol.Execution
import LfzkV2.Standalone.ZeroKnowledge.StrandCanonicalContext
import LfzkV2.Standalone.ZeroKnowledge.FrontendCanonicalRows
import LfzkV2.Standalone.ZeroKnowledge.StrandCanonicalSchedule

/-! Actual honest execution (`Current.ZeroKnowledge.StrandCanonicalExecution`
for one field): columns precede the root, numbered challenge reads follow it,
and rawReal retains the whole observer view. Completeness imports this module
without importing privacy. -/
noncomputable section
namespace LfzkV2.Standalone.ZeroKnowledge.StrandCanonicalExecution
open LfzkV2.Current LfzkV2.Current.ZeroKnowledge
open LfzkV2.Standalone.ZeroKnowledge.Frontend
open SumcheckV2 TranscriptV2 LigeroFamily
open scoped Classical

variable {c : Standalone.CertifiedProfile} {B : Type} [Field B] [Fintype B] [DecidableEq B] [Algebra (ZMod 2) B]
variable (S : Runtime c B) (hdeg : 2*c.t-1 ≤ c.k) (frontierFits : c.t*(Nat.clog 2 c.n+1) ≤ 2^32-1)
local instance : DecidableEq (Fin c.n) := fun a b => Classical.propDecidable (a = b)
local notation "Request" => S.fmt.Request
local notation "FrontendCoins" => CompleteHonest.Tape S × CompleteHonest.Masks (B := B)
local notation "BackendCoins" => Backend.ProfileTape S.openings_lt hdeg S.nodes S.binary.cells
local notation "Public" => CompleteCanonicalVerifier.publicConfig S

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

variable (before : Merkle.RandomOracle.Tree Bytes Digest Context preQueries)
variable (requestOf : Context → S.fmt.Request)
variable (after : Context → Option (CanonicalRuntime.FormatOutput S.binary S.fmt) →
  Merkle.RandomOracle.Tree Bytes Digest Observed postQueries)

def columns (coins : HonestCoins) (context : Context) : Fin c.n → Column :=
  let cells := FrontendCanonicalRows.cells S (fun _ => original context) coins.1 (requestOf context)
  fun index => ToLeaf (StrandCanonicalBackend.committedColumns S hdeg cells coins.2 index)

def frontend (coins : FrontendCoins) (context : Context) (request : Request) (root : Digest) (SHA : Strand.Oracle) :
    Standalone.Body S.g B (OpeningBody.Authentication S.g) :=
  FrontendCanonicalRows.honestBody S metadata (fun _ => original context)
    (StrandCanonicalContext.actualOracle S roundSampler SHA) coins request root


def response (coins : HonestCoins) (context : Context) (request : Request) (root : Digest) (SHA : Strand.Oracle) :
    Option (StrandCanonicalBackend.BackendOutput S) :=
  StrandCanonicalBackend.respondHonest S metadata hdeg roundSampler batchingSamples request
    (frontend S metadata original roundSampler coins.1 context request root SHA) SHA
    (FrontendCanonicalRows.cells S (fun _ => original context) coins.1 request) coins.2

local notation "Response" => response S hdeg metadata original roundSampler batchingSamples
local notation "OtherOracle" => StrandCanonicalBackend.nonleafOracle S
local notation "Prepare" => StrandCanonicalBackend.prepare S metadata frontierFits roundSampler

theorem frontend_congr (coins : FrontendCoins) (context : Context) (request : Request) (root : Digest)
    (first second : Strand.Oracle) (agree : ∀ input : Strand.Input, first input.encode = second input.encode) :
    frontend S metadata original roundSampler coins context request root first = frontend S metadata original roundSampler coins context request root second := by
  exact congrArg (fun logical => FrontendCanonicalRows.honestBody S metadata (fun _ => original context)
    logical coins request root)
    (StrandCanonicalBackend.logicalOracle_congr S roundSampler S.protocol.cfg.fallback first second agree)

theorem response_congr (coins : HonestCoins) (context : Context) (request : Request) (root : Digest)
    (first second : Strand.Oracle) (agree : ∀ input : Strand.Input, first input.encode = second input.encode) :
    Response coins context request root first = Response coins context request root second := by
  have front := frontend_congr S metadata original roundSampler coins.1 context request root first second agree
  exact (congrArg (fun value => StrandCanonicalBackend.respondHonest S metadata hdeg roundSampler batchingSamples
    request value first (FrontendCanonicalRows.cells S (fun _ => original context) coins.1 request) coins.2)
    front).trans
    (StrandCanonicalBackend.respondHonest_congr S metadata hdeg roundSampler batchingSamples request _ first second
      _ _ agree)

def stage (coins : HonestCoins) (context : Context)
    (read : StrandGhostMerkle.Observer.Other Codec Dec → Digest) (root : Digest) :
    StrandGhostMerkle.Schedule.Prepared c.n MerkleNonce Column Digest Bytes
      (Option (CanonicalRuntime.FormatOutput S.binary S.fmt) × Observed) postQueries :=
  let SHA := OtherOracle read
  Prepare (requestOf context) (frontend S metadata original roundSampler coins.1 context (requestOf context) root SHA)
    (Response coins context (requestOf context) root SHA) SHA (after context)

local notation "Stage" => stage S hdeg frontierFits metadata original roundSampler batchingSamples requestOf after
local notation "Columns" => columns S hdeg original requestOf

/-- The nonce-independent stage uses exactly the real oracle at every
numbered strand address; dummy leaf answers are never inspected. -/
theorem stage_eq (coins : HonestCoins) (context : Context) (SHA : Strand.Oracle) (root : Digest) :
    Stage coins context (fun raw => SHA raw.val) root =
      Prepare (requestOf context) (frontend S metadata original roundSampler coins.1 context (requestOf context) root SHA)
        (Response coins context (requestOf context) root SHA) SHA (after context) := by
  have agree := StrandCanonicalBackend.nonleafOracle_agree S SHA
  have front := frontend_congr S metadata original roundSampler coins.1 context (requestOf context) root _ SHA agree
  have back := response_congr S hdeg metadata original roundSampler batchingSamples coins context
    (requestOf context) root _ SHA agree
  exact (congrArg₂ (fun front' back => Prepare (requestOf context) front' back
    (OtherOracle (fun raw => SHA raw.val)) (after context)) front back).trans
    (StrandCanonicalBackend.prepare_oracle_congr S metadata frontierFits roundSampler (requestOf context)
      _ _ _ SHA (after context) agree)

local notation "AuxiliaryCoins" => (Fin c.n → MerkleNonce) × (Fin c.n → Digest)
local notation "PublicView" => Current.Protocol.Execution.PublicView Context
  (CanonicalRuntime.FormatOutput S.binary S.fmt) Observed

/-- The byte-oracle experiment receives one oracle. The auxiliary labels are
unused on the real side, and make no change to its distribution. -/
def rawReal (coin : HonestCoins × AuxiliaryCoins) (SHA : Strand.Oracle) : PublicView :=
  StrandGhostMerkle.Schedule.honest Codec Dec before (Columns coin.1) (Stage coin.1) SHA coin.2.1

end LfzkV2.Standalone.ZeroKnowledge.StrandCanonicalExecution
