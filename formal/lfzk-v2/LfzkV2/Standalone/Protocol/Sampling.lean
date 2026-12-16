import LfzkV2.Standalone.Protocol.ExecutionSampler
import LfzkV2.Standalone.StrandRoleSampling

/-! Role-specific sampling data of the standalone proof, independent of
soundness composition (`Current.Protocol.Sampling` for one field). -/
noncomputable section
namespace LfzkV2.Standalone.Protocol.Sampling
open LfzkV2.Current
open Standalone.ApplicationSetup QueryRuntime Merkle.RandomOracle TranscriptV2
open Current.Application (FieldBackend)
open scoped Classical

variable (c : Standalone.CertifiedProfile)
variable {g : Standalone.Geometry} {F' B : Type}
variable [Field B] [Fintype B] [DecidableEq B] [Algebra (ZMod 2) B]
variable {blocks : ℕ}
variable (binary : BinaryPublic B)
variable (P : FieldBackend B c.k c.s c.n c.t)
variable (countBinary binaryCapacity : ℕ)
variable (fmt : Format g F' binary.nPublic)
local notation "Answer" => IdealRuntime.Answer binary P countBinary binaryCapacity
local notation "Point" => fmt.Point
local notation "kind" => StrandRoleSampling.roleKind binary.degree
local notation "RoleValue" => StrandRoleSampling.Value B binary.Original
  (IdealRuntime.RawBinary P countBinary) (Fin c.t ↪ Fin c.n)
local notation "RoleUnused" => StrandRoleSampling.Unused B binary.Original
  (IdealRuntime.RawBinary P countBinary) (Fin c.t ↪ Fin c.n) binaryCapacity

def values : Point → Type
  | .round index .. => RoleValue (kind (g.roles.get index))
  | .finalSeal .. => Answer

def unused : Point → Type
  | .round index .. => RoleUnused (kind (g.roles.get index))
  | .finalSeal .. => Unit

local instance answerFintype : Fintype Answer := by
  dsimp only [IdealRuntime.Answer,IdealSamples.Answer]
  infer_instance

local notation "Values" => values c binary P countBinary binaryCapacity fmt
local notation "Unused" => unused c binary P countBinary binaryCapacity fmt

local instance valuesFintype (point : Point) : Fintype (Values point) := by
  cases point <;> dsimp only [values] <;> infer_instance

variable (binaryPlan : FrontendSchedule.Plan B binary.circuit)
variable (binaryGeometry : binaryPlan.frontend = g.binary)
variable (binaryFits : binaryPlan.capacity ≤ binaryCapacity)
variable (degreeFits : binary.degree ≤ binaryCapacity)
local notation "fitsRoles" => StrandRoleSampling.roleFits binaryCapacity g binaryPlan
  binaryGeometry binaryFits binary.degree degreeFits

/-- Only ordinary boundaries consume field samples. The final node's
identity factor is unused by the physical verifier; its seal is a raw PRF
answer, not an extra sampled field challenge. -/
def factor (point : Point) : Answer ≃ Values point × Unused point := by
  cases point with
  | round index history block =>
      exact StrandRoleSampling.factor B binary.Original
        (IdealRuntime.RawBinary P countBinary) (Fin c.t ↪ Fin c.n)
        binaryCapacity (kind (g.roles.get index)) (fitsRoles index)
  | finalSeal history body => exact (Equiv.prodUnique Answer Unit).symm

local notation "Factor" => factor c binary P countBinary binaryCapacity fmt
  binaryPlan binaryGeometry binaryFits degreeFits

variable (cfg : RuntimeVerifier.Public (g := g) binary P (F' := F')
  (Base := fmt.Base) (Key := fmt.Key)
  (C := IdealRuntime.Answer binary P countBinary binaryCapacity) (Salt := Fin c.n × MerkleNonce))
variable (sample : (point : fmt.Point) →
  Tree Strand.Word Digest (Option (values c binary P countBinary binaryCapacity fmt point)) blocks)
def sampler (point : Point) : Tree Strand.Word Digest (Option Answer) blocks :=
  StrandSampling.read (Factor point) cfg.fallback (sample point)

end LfzkV2.Standalone.Protocol.Sampling

namespace LfzkV2.Standalone.Protocol
open LfzkV2.Current
open Merkle.RandomOracle TranscriptV2
open scoped Classical
variable {c : Standalone.CertifiedProfile} {g : Standalone.Geometry} {F' B : Type}
variable [Field B] [Fintype B] [DecidableEq B] [Algebra (ZMod 2) B]

namespace Setup
variable (S : Setup c g F' B)

abbrev RoleValue (point : S.Point) := Sampling.values c S.binary S.P
  S.countBinary S.binaryCapacity S.fmt point

abbrev RoleUnused (point : S.Point) := Sampling.unused c S.binary S.P
  S.countBinary S.binaryCapacity S.fmt point

abbrev roleFits := StrandRoleSampling.roleFits S.binaryCapacity g S.binaryPlan
  S.binaryGeometry S.binaryFits S.binary.degree S.degreeFits

abbrev factor (point : S.Point) := Sampling.factor c S.binary S.P
  S.countBinary S.binaryCapacity S.fmt S.binaryPlan S.binaryGeometry S.binaryFits S.degreeFits point

end Setup

/-- Role-specific sample values before filling unused answer coordinates. -/
structure SamplerData (S : Setup c g F' B) (blocks : ℕ) where
  sample : (point : S.Point) → Tree Strand.Word Digest (Option (S.RoleValue point)) blocks

/-- The accepted balanced-sampling assumption used by soundness. A zero
fiber remains permitted; no additional completeness or abort claim is made. -/
structure SamplerLaws {S : Setup c g F' B} {blocks : ℕ} (data : SamplerData S blocks) where
  fiber : S.Point → ℕ
  uniform : ∀ point value,
    (Finset.univ.filter fun stream => ((data.sample point).run stream).1 = some value).card = fiber point

structure Sampler (S : Setup c g F' B) (blocks : ℕ) where
  data : SamplerData S blocks
  laws : SamplerLaws data

namespace SamplerData
variable {S : Setup c g F' B}
variable {blocks : ℕ} (sampler : SamplerData S blocks)

abbrev execution : ExecutionSampler S blocks where
  sample := Sampling.sampler c S.binary S.P S.countBinary S.binaryCapacity S.fmt S.binaryPlan
    S.binaryGeometry S.binaryFits S.degreeFits S.cfg sampler.sample

end SamplerData
end LfzkV2.Standalone.Protocol
