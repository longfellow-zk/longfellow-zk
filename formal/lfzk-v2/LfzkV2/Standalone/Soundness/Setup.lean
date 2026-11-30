import LfzkV2.Current.StrandMerkleMissingQueries
import LfzkV2.Standalone.Protocol.Setup
import LfzkV2.Standalone.StatementCompiler

/-! Structural inputs needed for extraction soundness of the standalone
proof (`Current.Soundness.Setup` for one field), kept separate from the
shared executable protocol model and the ZK sampler interface. -/
namespace LfzkV2.Standalone.Soundness
open LfzkV2.Current

structure Inputs {c : Standalone.CertifiedProfile} {g : Standalone.Geometry} {F' B : Type}
    [Field B] [Fintype B] [DecidableEq B] [Algebra (ZMod 2) B]
    (protocol : Protocol.Setup c g F' B) where
  layout : Fin (protocol.binary.cells+2) ↪ (Fin protocol.P.backend.nw × Fin protocol.P.backend.q)
  layoutCorrect : StatementCompiler.addresses protocol.P protocol.binary.cells = some layout
  bodyFits : protocol.fmt.bodyBound ≤ CanonicalPrefix.maxLength

structure Setup (c : Standalone.CertifiedProfile) (g : Standalone.Geometry) (F' B : Type)
    [Field B] [Fintype B] [DecidableEq B] [Algebra (ZMod 2) B] where
  protocol : Protocol.Setup c g F' B
  inputs : Inputs protocol
  fits : g.roles.length < 2^64
  fallbackPath : StrandMerkleMissingQueries.SelectedPath (n := c.n) (Salt := Fin c.n × MerkleNonce)
    («M» := (Joint.Single.family protocol.First).Leaf) (D := Digest) (Enc := Bytes)
  /-- The global absorption invariant: only the statement, setup constants,
  prover messages and fixed labels are absorbed. -/
  setupOnly : protocol.fmt.SetupOnly protocol.metadata
  bindSalt : ∀ (key : protocol.fmt.Key) (column : Fin c.n) (nonce : MerkleNonce),
    protocol.cfg.bindSalt key column nonce = (column,nonce)

namespace Setup
variable {c : Standalone.CertifiedProfile} {g : Standalone.Geometry} {F' B : Type}
  [Field B] [Fintype B] [DecidableEq B] [Algebra (ZMod 2) B]

theorem independent (S : Setup c g F' B) :
    S.protocol.fmt.ChallengeIndependent S.protocol.metadata :=
  S.setupOnly.challengeIndependent

end Setup
end LfzkV2.Standalone.Soundness
