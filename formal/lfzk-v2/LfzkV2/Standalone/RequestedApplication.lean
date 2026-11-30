import LfzkV2.Standalone.RuntimeAdaptiveVerifier

/-! Public-vector readback identifies the application checked on an accepted
path with the caller's request (`Current.RequestedApplication` for one
field). The algebraic system is still reconstructed by the runtime decoder;
it is never supplied as a correctness certificate. -/
noncomputable section
namespace LfzkV2.Standalone.RequestedApplication
open LfzkV2.Current
open Standalone.Application Standalone.ApplicationSetup Standalone.RuntimeAdaptive
open Current.Application (FieldBackend)
open scoped Classical

variable {g : Standalone.Geometry} {F' Base Key C B Salt : Type}
variable [Field B] [Fintype B] [DecidableEq B] [Algebra (ZMod 2) B] [Fintype C]
variable {k s n t : ℕ}
variable (binary : BinaryPublic B)
variable (P : FieldBackend B k s n t)
variable (cfg : RuntimeVerifier.Public (g := g) binary P (F' := F')
  (Base := Base) (Key := Key) (C := C) (Salt := Salt))
variable (hashPublic : Key → Option (Fin binary.nPublic → Bool))
local notation "Point" => RuntimeVerifier.Point (g := g) (F' := F') (Base := Base) (Key := Key)
local notation "System" => RuntimeVerifier.System binary (C := C)

omit [Fintype C] in
/-- Once the actual prefix reader recovers the request, the adaptive
application reader is exactly the ordinary constructor for those values. -/
theorem application_eq (point : Point) (past : Fin point.rank → C)
    (bits : Fin binary.nPublic → Bool) (hbits : hashPublic point.context = some bits) :
    RuntimeAdaptive.application binary P cfg hashPublic point past =
      ApplicationPrefix.decodeChecked (binaryWithBits binary bits) cfg.packingDegree cfg.binaryField
        cfg.binaryDecode cfg.binaryNonzero cfg.fallback point past := by
  simp only [RuntimeAdaptive.application,Option.bind_eq_bind,hbits,Option.bind_some]

omit [Fintype C] in
/-- The successful checked constructor preserves the requested public
vector in the circuit's input array. -/
theorem checked_true (bits : Fin binary.nPublic → Bool)
    (bd : BinaryData (binaryWithBits binary bits) C) (A : System)
    (h : ApplicationSetup.decode (binaryWithBits binary bits) bd = some A)
    (w : WitnessSelection.Candidate B binary.Original) (htrue : A.True w) :
    binary.circuit.Satisfies (ApplicationViews.inputs (binaryWithBits binary bits)
      (ApplicationViews.binaryValues (binaryWithBits binary bits) w)) := by
  unfold ApplicationSetup.decode at h
  split at h
  · cases Option.some.inj h
    exact htrue
  · contradiction

end LfzkV2.Standalone.RequestedApplication
