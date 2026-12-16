import LfzkV2.Standalone.RuntimeAdaptive
import LfzkV2.Standalone.RuntimeShape

/-! All adaptive application views of the standalone proof read the public
bits from their actual binding position (`Current.RuntimeAdaptiveViews` for
one field). Static topology, the cell map and the uniform samplers are shared
by every request. -/
noncomputable section
namespace LfzkV2.Standalone.RuntimeAdaptiveViews
open LfzkV2.Current
open Standalone.ApplicationSetup Standalone.ApplicationViews Standalone.RuntimeAdaptive
open Current.Application (FieldBackend)
open Current.ApplicationOracle (PackingData)
open scoped Classical

variable {g : Standalone.Geometry} {F' Base Key C B Salt Oracle : Type}
variable [Field B] [Fintype B] [DecidableEq B] [Algebra (ZMod 2) B] [Fintype C]
variable {k s n t : ℕ}
variable (binary : BinaryPublic B)
variable (P : FieldBackend B k s n t)
variable (cfg : RuntimeVerifier.Public (g := g) binary P (F' := F')
  (Base := Base) (Key := Key) (C := C) (Salt := Salt))
variable (S : RuntimeSource.Source (g := g) (F' := F') (Base := Base) (Key := Key) (C := C) binary
  (Oracle := Oracle))
variable (laws : RuntimeSource.SamplerLaws binary P cfg S)
variable (hashPublic : Key → Option (Fin binary.nPublic → Bool))
variable (binaryTemplate : FrontendSchedule.Plan B binary.circuit)
variable (binaryFits : binaryTemplate.capacity ≤ laws.binaryCapacity)
local notation "Point" => RuntimeVerifier.Point (g := g) (F' := F') (Base := Base) (Key := Key)
local notation "Candidate" => WitnessSelection.Candidate B binary.Original

/-- A missing public vector is a rejected parse, not a default statement. It
is fixed by the query input before its answer is sampled. -/
def publics (point : Point) : Option (Fin binary.nPublic → Bool) := hashPublic point.context

def readBinaryView (point : Point) (past : Fin point.rank → C) :
    Option (FrontendView B binary.Pad Candidate Point C) := do
  let bits ← publics binary hashPublic point
  ApplicationViews.readBinaryView (binaryWithBits binary bits) laws.binaryCapacity binaryTemplate
    cfg.binaryDecode cfg.binaryNonzero laws.binaryDecoder binaryFits
    cfg.binaryField cfg.fallback point past

def readPacking (point : Point) (past : Fin point.rank → C) :
    Option (PackingData (ZMod 2) B (Fin binary.degree) (Fin binary.words) binary.Slot Candidate) := do
  let bits ← publics binary hashPublic point
  ApplicationViews.readPackingPacket (binaryWithBits binary bits) cfg.packingDegree cfg.binaryField
    cfg.binaryDecode cfg.binaryNonzero cfg.fallback point past

end LfzkV2.Standalone.RuntimeAdaptiveViews
