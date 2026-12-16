import LfzkV2.Standalone.WireBlocks
import LfzkV2.Standalone.PublicRequest
import LfzkV2.Standalone.RuntimeAdaptiveVerifier

/-! The request and output types of the standalone format, named by its
public shape alone (`Current.CanonicalRequest` for one field). -/
namespace LfzkV2.Standalone.CanonicalRequest
open LfzkV2.Current

variable {g : Standalone.Geometry} {F' : Type}

/-- The public request a proof answers: the statement context and the
circuit's public bits. -/
abbrev Request (publicCount : ℕ) := PublicRequest publicCount

abbrev Output := Replay.Output g F' (OpeningBody.Authentication g)

end LfzkV2.Standalone.CanonicalRequest

namespace LfzkV2.Standalone.CanonicalRuntime
open LfzkV2.Current
variable {g : Standalone.Geometry} {F' B : Type}
variable [Field B] [Fintype B] [DecidableEq B] [Algebra (ZMod 2) B]

/-- Runtime outputs for requests of the standalone format; equal to
`FormatOutput binary fmt` for the deployed format. -/
abbrev Output (binary : ApplicationSetup.BinaryPublic B) :=
  RuntimeAdaptiveVerifier.Output (g := g) (F' := F')
    (Request := CanonicalRequest.Request binary.nPublic)

end LfzkV2.Standalone.CanonicalRuntime
