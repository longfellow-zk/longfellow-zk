import LfzkV2.Standalone.CanonicalRequest
import LfzkV2.Standalone.ZeroKnowledge.StrandCanonicalBackend
import LfzkV2.Standalone.ZeroKnowledge.FrontendRuntimeStatement

/-! Public runtime configuration and actual numbered challenge oracle, shared
by execution, completeness and privacy
(`Current.ZeroKnowledge.StrandCanonicalContext` for one field). -/
noncomputable section
namespace LfzkV2.Standalone.ZeroKnowledge.StrandCanonicalContext
open LfzkV2.Current LfzkV2.Current.ZeroKnowledge
open TranscriptV2
open scoped Classical

variable {c : Standalone.CertifiedProfile} {B : Type} [Field B] [Fintype B] [DecidableEq B] [Algebra (ZMod 2) B]
variable (S : Runtime c B)
variable {blocks : ℕ}
variable (roundSampler : S.fmt.Point →
  Merkle.RandomOracle.Tree Strand.Word Strand.Digest (Option S.protocol.Answer) blocks)
variable (SHA : Strand.Oracle)

def actualOracle : S.fmt.Point → Digest × S.protocol.Answer :=
  StrandCanonicalBackend.logicalOracle S roundSampler S.protocol.cfg.fallback SHA

end LfzkV2.Standalone.ZeroKnowledge.StrandCanonicalContext
