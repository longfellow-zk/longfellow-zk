import LfzkV2.Standalone.Protocol.Setup
import TranscriptV2.StrandEncoding

/-! Executable sampling data of the standalone proof, without role-factor
constructions or balance laws (`Current.Protocol.ExecutionSampler` for one
field). Privacy and honest execution need only this interface. -/
namespace LfzkV2.Standalone.Protocol
open LfzkV2.Current
open Merkle.RandomOracle TranscriptV2

/-- A physical sampler may fail. This record assumes neither balanced
fibers nor successful sampling. -/
structure ExecutionSampler
    {c : Standalone.CertifiedProfile} {g : Standalone.Geometry} {F' B : Type}
    [Field B] [Fintype B] [DecidableEq B] [Algebra (ZMod 2) B]
    (S : Setup c g F' B) (blocks : ℕ) where
  sample : S.Point → Tree Strand.Word Digest (Option S.Answer) blocks

end LfzkV2.Standalone.Protocol
