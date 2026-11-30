import LfzkV2.Standalone.RuntimeAdaptiveCharges
import LfzkV2.Standalone.RuntimeShape

/-! Actual query roles of the standalone proof under any request-family
encoding (`Current.RuntimeAdaptiveRoles` for one field). The schedule is
fixed by the public frontend plan; adaptive public bits add no rounds. -/
noncomputable section
namespace LfzkV2.Standalone.RuntimeAdaptiveRoles
open LfzkV2.Current
open Standalone.RuntimeAdaptiveCharges Standalone.ApplicationSetup Standalone.ApplicationViews
open Standalone.ApplicationOracle Standalone.RuntimeAdaptive RecursivePolygero SumcheckV2
open Current.Application (FieldBackend)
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
variable (e : Replay.Encoding g F' (RuntimeVerifier.Authentication (g := g)) Key
  (Base × ProtocolWrites.Fresh g F') C)
variable (initialLink : Digest)
variable (proof : Replay.Output g F' (RuntimeVerifier.Authentication (g := g)))
variable (H : RuntimeVerifier.Point (g := g) (F' := F') (Base := Base) (Key := Key) → Digest × C)

variable (readers : RuntimeAdaptiveCharges.Readers (g := g) (F' := F') (Base := Base)
  (Key := Key) (C := C) binary)

omit [Fintype C] in
theorem point_role (i : Fin g.roles.length) :
    ((e.chain initialLink).point proof H i.val).role = some (g.roles.get i) :=
  Input.role_eq_of_rank _ i ((e.chain initialLink).point_rank proof H i.isLt.le)

omit [Fintype C] in
theorem point_role_of_get (i : ℕ) (hi : i < g.roles.length) (role : Role)
    (hget : g.roles[i]? = some role) : ((e.chain initialLink).point proof H i).role = some role := by
  have hrole : g.roles.get ⟨i,hi⟩ = role :=
    Option.some.inj ((List.getElem?_eq_getElem (l := g.roles) hi).symm.trans hget)
  simpa only [hrole] using point_role e initialLink proof H ⟨i,hi⟩

theorem roleCharge_frontend (role : Role) (point : Point)
    (answer : Digest × C) (h : frontendSide role = some .binary) :
    roleCharge S laws readers role point H answer = frontendCharge S readers.binaryRead point H answer := by
  cases role with
  | inputAssertions participant entries => cases participant <;> cases h; rfl
  | assertions participant stage entries fragments => cases participant <;> cases h; rfl
  | sumcheck participant stage round => cases participant <;> cases h; rfl
  | terminal participant stage => cases participant <;> cases h; rfl
  | combine participant stage entries fragments last => cases participant <;> cases h; rfl
  | fingerprint | rowBatching | conversion | packing | batching | opening => cases h

/-- The fixed binary plan fixes the frontend's roles and boundaries; adaptive
public bits introduce none. -/
theorem binary_single (binaryGeometry : binaryTemplate.frontend = g.binary)
    (query : ℕ) (hquery : query < FrontendReplay.slots binary.circuit) (answer : Digest × C) :
    single S laws readers ((e.chain initialLink).point proof H (g.binaryStart+query)) H answer =
      frontendCharge S readers.binaryRead ((e.chain initialLink).point proof H (g.binaryStart+query)) H answer := by
  have hslots : FrontendReplay.slots binary.circuit = (g.binary.roles .binary).length := by
    rw [binaryTemplate.slots_eq_roles_length .binary]
    exact congrArg (fun frontend => (frontend.roles .binary).length) binaryGeometry
  let i : Fin (g.binary.roles .binary).length := ⟨query,by omega⟩
  have hr := point_role e initialLink proof H (g.binaryIndex i)
  change ((e.chain initialLink).point proof H (g.binaryStart+query)).role =
    some (g.roles.get (g.binaryIndex i)) at hr
  rw [g.binary_role_get i] at hr
  have hs := Current.RuntimeShape.frontend_side .binary g.binary _ (List.get_mem _ i)
  unfold single
  rw [hr]
  exact roleCharge_frontend binary P cfg S laws H readers _ _ answer hs

theorem packing_single (answer : Digest × C) :
    single S laws readers ((e.chain initialLink).point proof H (ApplicationPrefix.packingIndex g)) H answer =
      indicator (packingBad S readers.packingRead laws.packingDecoder
        ((e.chain initialLink).point proof H (ApplicationPrefix.packingIndex g)) H answer.2) := by
  have nontrivial : g.packingDegree ≠ 1 := ne_of_gt g.packingNontrivial
  have hindex : ApplicationPrefix.packingIndex g < g.roles.length := by
    have hlength := g.roles_length
    simp only [ApplicationPrefix.packingIndex,Geometry.binaryStart,if_neg nontrivial] at *
    omega
  have hr := point_role_of_get e initialLink proof H _ hindex .packing (RuntimeShape.packing_get g nontrivial)
  simp only [single,hr,roleCharge]

theorem fingerprint_single (answer : Digest × C) :
    single S laws readers ((e.chain initialLink).point proof H 0) H answer =
      indicator (S.selection ((e.chain initialLink).point proof H 0) H answer.2) := by
  have hindex : 0 < g.roles.length := by rw [g.roles_length]; omega
  have hget : g.roles[0]? = some .fingerprint := by rw [g.roles_eq]; rfl
  have hr := point_role_of_get e initialLink proof H 0 hindex .fingerprint hget
  simp only [single,hr,roleCharge]

end LfzkV2.Standalone.RuntimeAdaptiveRoles
