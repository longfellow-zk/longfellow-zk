import LfzkV2.Current.CanonicalPrefix
import LfzkV2.Standalone.RuntimeAdaptive
import LfzkV2.Current.ByteOracleTransport
import LfzkV2.Current.ProofOutput
import LfzkV2.Standalone.Replay

/-! The one-field part of `Current.ProofOutput`; the generic part is imported. -/
noncomputable section
namespace LfzkV2.Standalone.ProofOutput
open LfzkV2.Current
open Merkle.RandomOracle Merkle.RandomOracle.TwoOracleTree
open scoped Classical
open LfzkV2.Current.ProofOutput
variable {g : Standalone.Geometry} {F' : Type} {Request : Type}
variable (complete : WholeCodec (Proof g F' (OpeningBody.Authentication g)))

/-- The complete-proof parser of a format: the body and its seal block. -/
def read (bytes : Bytes) : Option (Proof g F' (OpeningBody.Authentication g)) :=
  complete.decode bytes

theorem read_encode (proof : Proof g F' (OpeningBody.Authentication g)) :
    read complete (complete.encode proof) = some proof :=
  complete.inverse proof

/-- A successful output parser accounts for the complete original stream,
including its final seal and with no ignored trailing bytes. -/
theorem read_canonical (bytes : Bytes) (proof : Proof g F' (OpeningBody.Authentication g))
    (h : read complete bytes = some proof) : complete.encode proof = bytes :=
  (complete.canonical bytes proof h).symm

def decode (fallback : Proof g F' (OpeningBody.Authentication g)) (raw : Request × Bytes) :
    RuntimeAdaptive.Output (g := g) (F' := F')
      (Auth := OpeningBody.Authentication g) (Request := Request) :=
  ⟨raw.1,(read complete raw.2).getD fallback⟩

end LfzkV2.Standalone.ProofOutput
