import LfzkV2.Current.IdealSamples

/-! One finite symbolic challenge alphabet for all roles of the standalone
proof (`Current.IdealSamples` for one field). The field-coordinate accessors
share one vector; the fingerprint coefficients and the batching samples each
remain grouped. Unused factors are analysis randomness, never extra hash
calls or bytes. -/
noncomputable section
namespace LfzkV2.Standalone.IdealSamples
open LfzkV2.Current
open Current.IdealSamples (vectorRead frontend)
open scoped Classical

inductive Component where
  | binary | binaryNonzero | fingerprints | batching | opening
  deriving DecidableEq, Fintype

variable (B IB RawBinary Openings : Type)
variable [Field B] [Fintype IB] [DecidableEq IB]
variable (binaryCapacity : ℕ)

def Data : Component → Type
  | .binary => Fin binaryCapacity → B
  | .binaryNonzero => Linear.TerminalSampling.Nonzero B
  | .fingerprints => WitnessSelection.Coins B IB
  | .batching => RawBinary
  | .opening => Openings

abbrev Answer := (component : Component) → Data B IB RawBinary Openings binaryCapacity component

variable [Fintype B] [DecidableEq B] [Fintype RawBinary] [Fintype Openings]

instance dataFintype (component : Component) : Fintype (Data B IB RawBinary Openings binaryCapacity component) := by
  cases component <;> dsimp only [Data] <;> infer_instance

/-- Every role component is an exact product factor of the common answer. -/
def factor (component : Component) :
    Answer B IB RawBinary Openings binaryCapacity ≃ Data B IB RawBinary Openings binaryCapacity component ×
      ((other : {other : Component // other ≠ component}) → Data B IB RawBinary Openings binaryCapacity other.val) :=
  Equiv.piSplitAt component _

def decoder (component : Component) : BalancedDecoder (Answer B IB RawBinary Openings binaryCapacity) (Data B IB RawBinary Openings binaryCapacity component) :=
  IdealProjections.decoder (factor B IB RawBinary Openings binaryCapacity component)

theorem decoder_apply (component : Component) (answer : Answer B IB RawBinary Openings binaryCapacity) :
    (decoder B IB RawBinary Openings binaryCapacity component).decode answer = answer component := rfl

def binaryFrontend (positive : 0 < binaryCapacity) :
    FrontendReplay.Decoder binaryCapacity (vectorRead (decoder B IB RawBinary Openings binaryCapacity .binary))
      (decoder B IB RawBinary Openings binaryCapacity .binaryNonzero).decode :=
  frontend (decoder B IB RawBinary Openings binaryCapacity .binary) (decoder B IB RawBinary Openings binaryCapacity .binaryNonzero) positive

def fingerprintBinaryDecoder : BalancedDecoder (Answer B IB RawBinary Openings binaryCapacity) (WitnessSelection.Coins B IB) :=
  decoder B IB RawBinary Openings binaryCapacity .fingerprints

end LfzkV2.Standalone.IdealSamples
