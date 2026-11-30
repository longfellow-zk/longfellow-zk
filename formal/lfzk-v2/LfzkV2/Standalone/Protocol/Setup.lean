import LfzkV2.Current.FrontendSchedule
import LfzkV2.Standalone.CanonicalRuntime
import LfzkV2.Standalone.CertifiedProfile
import LfzkV2.Standalone.IdealRuntime
import LfzkV2.Standalone.MerkleWireCodec

/-! Public protocol data of the standalone proof and its structural
consistency (`Current.Protocol.Setup` for one field). This record contains no
execution, failure-cover or probabilistic soundness hypotheses. -/
namespace LfzkV2.Standalone.Protocol
open LfzkV2.Current
open Standalone.ApplicationSetup TranscriptV2
open Current.Application (FieldBackend)

structure Setup (c : Standalone.CertifiedProfile) (g : Standalone.Geometry) (F' B : Type)
    [Field B] [Fintype B] [DecidableEq B] [Algebra (ZMod 2) B] where
  binary : BinaryPublic B
  P : FieldBackend B c.k c.s c.n c.t
  countBinary : ℕ
  binaryCapacity : ℕ
  /-- The transcript format. -/
  fmt : Format g F' binary.nPublic
  binaryPlan : FrontendSchedule.Plan B binary.circuit
  binaryGeometry : binaryPlan.frontend = g.binary
  binaryFits : binaryPlan.capacity ≤ binaryCapacity
  degreeFits : binary.degree ≤ binaryCapacity
  cfg : RuntimeVerifier.Public (g := g) binary P (F' := F')
    (Base := fmt.Base) (Key := fmt.Key)
    (C := IdealRuntime.Answer binary P countBinary binaryCapacity)
    (Salt := Fin c.n × MerkleNonce)
  binaryCount : fmt.binaryPublic = binary.nPublic
  metadata : fmt.RequestMetadata (IdealRuntime.Answer binary P countBinary binaryCapacity)
  columnsFit : c.n ≤ 2^64

namespace Setup
variable {c : Standalone.CertifiedProfile} {g : Standalone.Geometry} {F' B : Type}
variable [Field B] [Fintype B] [DecidableEq B] [Algebra (ZMod 2) B]
variable (S : Setup c g F' B)

abbrev Answer := IdealRuntime.Answer S.binary S.P S.countBinary S.binaryCapacity
abbrev Point := S.fmt.Point
abbrev Value := S.fmt.Value
abbrev Output := CanonicalRuntime.FormatOutput S.binary S.fmt

noncomputable abbrev ideal := IdealRuntime.challengePublic S.binary S.P
  S.countBinary S.binaryCapacity S.cfg

noncomputable abbrev wire := CanonicalRuntime.wirePublic S.binary S.P S.fmt S.ideal

noncomputable abbrev earlier := CanonicalRuntime.earlier S.binary S.P S.fmt S.ideal S.binaryCount S.metadata

noncomputable abbrev chain := RuntimeAdaptiveVerifier.chain S.binary S.P S.wire S.earlier
abbrev bodyCodec := S.fmt.body
abbrev hashPublic := S.fmt.hashPublic
abbrev context := S.fmt.key
noncomputable abbrev draw := IdealRuntime.draw S.binary S.P S.countBinary S.binaryCapacity S.cfg
abbrev First := (S.P.indexed S.countBinary).participant
abbrev merkleCodec := MerkleWireCodec.codec S.First S.fmt.scalars
  S.cfg.binaryField S.fmt.jointContext S.columnsFit
abbrev merkleDecoders := MerkleWireCodec.decoders S.First S.fmt.scalars
  S.cfg.binaryField S.fmt.jointContext S.columnsFit

end Setup
end LfzkV2.Standalone.Protocol
