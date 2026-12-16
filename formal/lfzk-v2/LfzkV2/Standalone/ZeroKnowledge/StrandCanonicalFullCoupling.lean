import LfzkV2.Standalone.ZeroKnowledge.StrandCanonicalExperiments

/-! The exact Ghost = Simulate coupling at one request
(`Current.ZeroKnowledge.StrandCanonicalFullCoupling` for one field): the
frontend coin change composed with the response-adaptive backend coin change
at the honest frontend's fixed statement. -/
noncomputable section
namespace LfzkV2.Standalone.ZeroKnowledge.StrandCanonicalFullCoupling
open LfzkV2.Current LfzkV2.Current.ZeroKnowledge
open LfzkV2.Standalone.ZeroKnowledge.Frontend
open SumcheckV2 TranscriptV2
open StrandCanonicalContext StrandCanonicalExperiments
open scoped Classical

variable {c : Standalone.CertifiedProfile} {B : Type} [Field B] [Fintype B] [DecidableEq B] [Algebra (ZMod 2) B]
variable (S : Runtime c B) (hdeg : 2*c.t-1 ≤ c.k) (frontierFits : c.t*(Nat.clog 2 c.n+1) ≤ 2^32-1)
local notation "Request" => S.fmt.Request
local notation "FrontendCoins" => CompleteHonest.Tape S × CompleteHonest.Masks (B := B)
local notation "BackendCoins" => Backend.ProfileTape S.openings_lt hdeg S.nodes S.binary.cells

variable (metadata : S.fmt.RequestMetadata S.protocol.Answer)
variable (original : S.fmt.Request → Fin S.binary.nPrivate → Bool)
variable {blocks : ℕ}
variable (roundSampler : S.fmt.Point →
  Merkle.RandomOracle.Tree Strand.Word Strand.Digest (Option S.protocol.Answer) blocks)
variable (batchingSamples : S.protocol.Answer →
  RuntimeVerifier.RawSamples S.binary S.protocol.P (CompleteCanonicalVerifier.publicConfig S))
variable (SHA : Strand.Oracle)
variable (pivotOne : S.binary.basis (CompleteSimulation.pivot S) = 1)
local notation "H" => actualOracle S roundSampler SHA
local notation "honestFront" => FrontendCanonicalRows.honestBody S metadata original H

include pivotOne in
theorem statementTruth (coins : FrontendCoins) (request : Request) (root : Digest)
    (valid : FrontendCanonicalRows.Valid S original request) :
    ∀ data, CompleteCanonicalVerifier.statementAt S metadata request (honestFront coins request root) H = some data →
      data.2.statement.Satisfies (Current.ZeroKnowledge.Backend.logical
        (FrontendCanonicalRows.cells S original coins request)) := by
  intro data parsed
  obtain ⟨known,parsedKnown,truth⟩ := FrontendCanonicalRows.exists_satisfied S metadata original H coins request root
    pivotOne valid
  have same : known = data := Option.some.inj (parsedKnown.symm.trans parsed)
  subst data
  exact truth

variable {Context Observed : Type} {postQueries : ℕ}

/-- Change backend masks at the fixed honest frontend, then change the
frontend coins. The inverse first recovers the honest frontend coins, which
identify the backend fiber to invert. This preserves uniform joint coins
although the backend statement depends on the frontend messages. -/
def coupling (request : Request) (root : Digest) (valid : FrontendCanonicalRows.Valid S original request) :
    (FrontendCoins × BackendCoins) ≃ (CompleteSimulation.Coins S × BackendCoins) :=
  let frontEquiv := FrontendCanonicalRows.frontendCoupling S metadata original H request root pivotOne valid
  let backendEquiv := fun coins : FrontendCoins =>
    StrandCanonicalBackend.responseCoupling S metadata hdeg roundSampler batchingSamples request
      (honestFront coins request root) SHA (FrontendCanonicalRows.cells S original coins request)
      (statementTruth S metadata original roundSampler SHA pivotOne coins request root valid)
  (Equiv.prodCongrRight backendEquiv).trans (frontEquiv.prodCongr (Equiv.refl BackendCoins))

theorem complete_view (request : Request) (root : Digest) (context : Context) (prior : List (Bytes × Digest))
    (after : Option (CanonicalRuntime.FormatOutput S.binary S.fmt) →
      Merkle.RandomOracle.Tree Bytes Digest Observed postQueries)
    (leaves : Fin c.n → Digest) (nonces : Fin c.n → MerkleNonce)
    (valid : FrontendCanonicalRows.Valid S original request)
    (coins : FrontendCoins × BackendCoins) :
    simulatedView S hdeg frontierFits metadata roundSampler batchingSamples SHA
      request root context prior after leaves nonces
      (coupling S hdeg metadata original roundSampler batchingSamples SHA pivotOne request root valid coins) =
    honestView S hdeg frontierFits metadata original roundSampler
      batchingSamples SHA request root context prior after leaves nonces coins := by
  rcases coins with ⟨frontendCoins,backendCoins⟩
  have front := FrontendCanonicalRows.frontend_view S metadata original H request root pivotOne valid frontendCoins
  simp only [simulatedView,honestView,coupling,Equiv.trans_apply,Equiv.prodCongr_apply,Equiv.prodCongrRight_apply,
    Equiv.refl_apply,Prod.map]
  rw [← front]
  rw [StrandCanonicalBackend.backend_view]

end LfzkV2.Standalone.ZeroKnowledge.StrandCanonicalFullCoupling
