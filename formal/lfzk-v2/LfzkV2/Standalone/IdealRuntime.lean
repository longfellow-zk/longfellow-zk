import LfzkV2.Standalone.IdealSamples
import LfzkV2.Standalone.RuntimeVerifier
import LfzkV2.Standalone.RuntimeSource
import LfzkV2.Current.OpeningSampling

/-! Standalone runtime challenge readers on the common finite ideal answer
(`Current.IdealRuntime` for one field). All uniformity statements below are
constructed from product projections; byte rejection is covered by the
explicit ideal-sampler oracle assumption. -/
noncomputable section
namespace LfzkV2.Standalone.IdealRuntime
open LfzkV2.Current
open Standalone.ApplicationSetup
open Current.Application (FieldBackend)
open scoped Classical

variable {g : Standalone.Geometry} {F' Base Key B Salt : Type}
variable [Field B] [Fintype B] [DecidableEq B] [Algebra (ZMod 2) B]
variable {k s n t : ℕ}
variable (binary : BinaryPublic B)
variable (P : FieldBackend B k s n t)
variable (countBinary binaryCapacity : ℕ)

abbrev RawBinary := Fin (Current.BackendChallenges.size countBinary P.backend.nw P.backend.s) → B
abbrev Answer := IdealSamples.Answer B binary.Original (RawBinary P countBinary) (Fin t ↪ Fin n)
  binaryCapacity

def component (kind : IdealSamples.Component) :=
  IdealSamples.decoder B binary.Original (RawBinary P countBinary) (Fin t ↪ Fin n) binaryCapacity kind

def fingerprintBinary := IdealSamples.fingerprintBinaryDecoder B binary.Original
  (RawBinary P countBinary) (Fin t ↪ Fin n) binaryCapacity

variable (cfg : RuntimeVerifier.Public (g := g) binary P (F' := F')
  (Base := Base) (Key := Key) (C := Answer binary P countBinary binaryCapacity) (Salt := Salt))

/-- Arithmetic/layout setup is retained. Every challenge callback is the
corresponding exact projection from the one common ideal answer. -/
def challengePublic : RuntimeVerifier.Public (g := g) binary P (F' := F')
    (Base := Base) (Key := Key) (C := Answer binary P countBinary binaryCapacity) (Salt := Salt) :=
  { cfg with
    countBinary := countBinary
    binaryDecode := fun answer index =>
      if hi : index < binaryCapacity then answer .binary ⟨index,hi⟩ else 0
    binaryNonzero := fun answer => answer .binaryNonzero
    fingerprintBinary := fun answer => answer .fingerprints
    sample := fun answer => answer .opening }

def draw : Answer binary P countBinary binaryCapacity →
    RuntimeVerifier.RawSamples binary P (challengePublic binary P countBinary binaryCapacity cfg) :=
  fun answer => answer .batching

def rawSampler : BalancedDecoder (Answer binary P countBinary binaryCapacity)
    (RuntimeVerifier.RawSamples binary P (challengePublic binary P countBinary binaryCapacity cfg)) :=
  component binary P countBinary binaryCapacity .batching

def querySampler : BalancedDecoder (Answer binary P countBinary binaryCapacity)
    (LigeroFamily.QuerySet n t) :=
  OpeningSampling.decoder
    (IdealSamples.factor B binary.Original (RawBinary P countBinary) (Fin t ↪ Fin n)
      binaryCapacity .opening)

theorem querySampler_decode :
    (querySampler binary P countBinary binaryCapacity).decode =
      RuntimeVerifier.queryDecoder binary P (challengePublic binary P countBinary binaryCapacity cfg) := rfl

variable {Oracle : Type}
variable (source : RuntimeSource.Source (g := g) (F' := F') (Base := Base)
  (Key := Key) (C := Answer binary P countBinary binaryCapacity) binary (Oracle := Oracle))

/-- The source's coin function is definitionally this projection for the
runtime's constructed selection source. No statement or list bound occurs
in this sampler constructor. -/
def samplerLaws (sourceCoins : source.coins = fun answer => answer .fingerprints)
    (binaryFits : binary.degree ≤ binaryCapacity) :
    RuntimeSource.SamplerLaws binary P (challengePublic binary P countBinary binaryCapacity cfg) source where
  binaryCapacity := binaryCapacity
  binaryDecoder := IdealSamples.binaryFrontend B binary.Original
    (RawBinary P countBinary) (Fin t ↪ Fin n) binaryCapacity
    (by have := binary.degree_gt; omega)
  packingDecoder := Current.IdealSamples.vectorBlock
    (component binary P countBinary binaryCapacity .binary) 0 binary.degree (by omega)
  packing_agrees answer i := by
    change _ = Current.IdealSamples.vectorRead
      (component binary P countBinary binaryCapacity .binary) answer i.val
    simpa only [Nat.zero_add] using congrFun (congrFun
      (Current.IdealSamples.vectorBlock_decode
        (component binary P countBinary binaryCapacity .binary)
        0 binary.degree (by omega)) answer) i
  selectionDecoder := fingerprintBinary binary P countBinary binaryCapacity
  selection_agrees answer := (congrFun sourceCoins answer).symm

end LfzkV2.Standalone.IdealRuntime
