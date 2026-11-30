import LfzkV2.Current.StrandRoleSampling
import LfzkV2.Standalone.IdealSamples
import LfzkV2.Standalone.Schedule

/-! The physical block sampled at a standalone boundary is a product factor
of the common ideal answer (`Current.StrandRoleSampling` for one field).
Frontend blocks use only their public coordinate width; the remaining vector
entries and all other roles are analysis randomness. Terminal reads use the
one nonzero scalar. No independent physical samples are added. The public
width lemmas and `refine` are reused. -/
noncomputable section
namespace LfzkV2.Standalone.StrandRoleSampling
open LfzkV2.Current
open Finset Standalone.IdealSamples
open Current.StrandRoleSampling (refine frontend_coordinates_le frontend_side)
open scoped Classical

/-- The physical shapes used by the standalone runtime. Vector lengths count
only this boundary's reads. Roles absent from the standalone schedule
(row batching, conversion) read nothing. -/
inductive Kind where
  | binary (count : ℕ)
  | binaryNonzero
  | fingerprints
  | batching
  | opening

def roleKind (packingDegree : ℕ) (role : Role) : Kind :=
  match role with
  | .inputAssertions .. | .assertions .. | .sumcheck .. | .combine .. =>
      .binary (FrontendSchedule.coordinates role)
  | .terminal .. => .binaryNonzero
  | .rowBatching | .conversion => .binary 0
  | .packing => .binary packingDegree
  | .fingerprint => .fingerprints
  | .batching => .batching
  | .opening => .opening

variable (B IB RawBinary Openings : Type)
variable [Field B]
variable (binaryCapacity : ℕ)

local notation "Answer" => IdealSamples.Answer B IB RawBinary Openings binaryCapacity
local notation "component" => IdealSamples.factor B IB RawBinary Openings binaryCapacity

def Value : Kind → Type
  | .binary count => Fin count → B
  | .binaryNonzero => Linear.TerminalSampling.Nonzero B
  | .fingerprints => WitnessSelection.Coins B IB
  | .batching => RawBinary
  | .opening => Openings

abbrev Complement (kind : Component) :=
  (other : {other : Component // other ≠ kind}) →
    IdealSamples.Data B IB RawBinary Openings binaryCapacity other.val

def Unused : Kind → Type
  | .binary count => ((Fin 0 → B) × (Fin (binaryCapacity-(0+count)) → B)) ×
      Complement B IB RawBinary Openings binaryCapacity .binary
  | .binaryNonzero => Complement B IB RawBinary Openings binaryCapacity .binaryNonzero
  | .fingerprints => Complement B IB RawBinary Openings binaryCapacity .fingerprints
  | .batching => Complement B IB RawBinary Openings binaryCapacity .batching
  | .opening => Complement B IB RawBinary Openings binaryCapacity .opening

def Fits : Kind → Prop
  | .binary count => count ≤ binaryCapacity
  | _ => True

section ScheduleFits
omit [Field B]

private theorem frontend_fits {F : Type} {out input : ℕ} {circuit : Layered.Circuit F out input}
    (plan : FrontendSchedule.Plan F circuit) (side : Side) (degree : ℕ)
    (capacity : plan.capacity ≤ binaryCapacity)
    (role : Role) (member : role ∈ plan.frontend.roles side) :
    Fits binaryCapacity (roleKind degree role) := by
  have width := (frontend_coordinates_le plan side role member).trans capacity
  have owner := frontend_side plan.frontend side role member
  cases role <;> simp only [frontendSide,Option.some.injEq,reduceCtorEq] at owner
  all_goals first | exact width | trivial

/-- Every scheduled block fits the same public capacity already used by the
actual frontend reader, including empty rounds and the packing round. -/
theorem roleFits {BF : Type} {bo bi : ℕ} {binaryCircuit : Layered.Circuit BF bo bi}
    (g : Standalone.Geometry) (binaryPlan : FrontendSchedule.Plan BF binaryCircuit)
    (binaryGeometry : binaryPlan.frontend = g.binary)
    (binaryFits : binaryPlan.capacity ≤ binaryCapacity)
    (degree : ℕ) (degreeFits : degree ≤ binaryCapacity)
    (index : Fin g.roles.length) :
    Fits binaryCapacity (roleKind degree (g.roles.get index)) := by
  have member := List.get_mem g.roles index
  generalize actual : g.roles.get index = role at member ⊢
  rw [g.roles_eq] at member
  simp only [List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with ((rfl | binaryMember) | packingMember) | (rfl | rfl)
  · trivial
  · rw [← binaryGeometry] at binaryMember
    exact frontend_fits binaryCapacity binaryPlan .binary degree binaryFits _ binaryMember
  · split_ifs at packingMember
    · cases packingMember
    · have equal := List.mem_singleton.mp packingMember
      rw [equal]
      exact degreeFits
  · trivial
  · trivial

end ScheduleFits

def binary (count : ℕ) (fits : count ≤ binaryCapacity) :=
  refine (component .binary) (IdealProjections.boundedSlice binaryCapacity 0 count (by simpa using fits))

/-- This supplies the dependent factor required by `StrandSampling.read`
and `oracle_on_success`. Its fit premise is a public coordinate bound. -/
def factor (kind : Kind) (fits : Fits binaryCapacity kind) :
    Answer ≃ Value B IB RawBinary Openings kind × Unused B IB RawBinary Openings binaryCapacity kind := by
  cases kind with
  | binary count => exact binary B IB RawBinary Openings binaryCapacity count fits
  | binaryNonzero => exact component .binaryNonzero
  | fingerprints => exact component .fingerprints
  | batching => exact component .batching
  | opening => exact component .opening

private theorem binary_value (count : ℕ) (fits : count ≤ binaryCapacity) (answer : Answer) (i : Fin count) :
    (binary B IB RawBinary Openings binaryCapacity count fits answer).1 i =
      answer .binary ⟨i.val,by have := i.isLt; omega⟩ := by
  change (IdealProjections.boundedSlice binaryCapacity 0 count (by simpa using fits)
    (answer .binary)).1 i = _
  simpa only [Nat.zero_add] using
    IdealProjections.boundedSlice_apply binaryCapacity 0 count (by simpa using fits) (answer .binary) i

/-- Whole factors are retained at fingerprint, batching and opening
boundaries. -/
theorem normalize_component (kind : Component) (fallback answer : Answer) :
    StrandSampling.normalize (component kind) fallback answer kind = answer kind :=
  StrandSampling.normalize_value (component kind) fallback answer

theorem normalize_binary (count : ℕ) (fits : count ≤ binaryCapacity)
    (fallback answer : Answer) (i : Fin count) :
    StrandSampling.normalize (binary B IB RawBinary Openings binaryCapacity count fits)
      fallback answer .binary ⟨i.val,by have := i.isLt; omega⟩ =
      answer .binary ⟨i.val,by have := i.isLt; omega⟩ := by
  simpa only [binary_value] using congrFun (StrandSampling.normalize_value
    (binary B IB RawBinary Openings binaryCapacity count fits) fallback answer) i

variable [Fintype B] [DecidableEq B] [Fintype IB] [DecidableEq IB]
variable [Fintype RawBinary] [Fintype Openings]

instance valueFintype (kind : Kind) : Fintype (Value B IB RawBinary Openings kind) := by
  cases kind <;> dsimp only [Value] <;> infer_instance

instance unusedFintype (kind : Kind) :
    Fintype (Unused B IB RawBinary Openings binaryCapacity kind) := by
  cases kind <;> dsimp only [Unused,Complement] <;> infer_instance

theorem normalize_binary_read (count : ℕ) (fits : count ≤ binaryCapacity)
    (fallback answer : Answer) (index : ℕ) (inside : index < count) :
    Current.IdealSamples.vectorRead (IdealSamples.decoder B IB RawBinary Openings binaryCapacity .binary)
      (StrandSampling.normalize (binary B IB RawBinary Openings binaryCapacity count fits)
        fallback answer) index =
      Current.IdealSamples.vectorRead (IdealSamples.decoder B IB RawBinary Openings binaryCapacity .binary)
        answer index := by
  have within : index < binaryCapacity := lt_of_lt_of_le inside fits
  simp only [Current.IdealSamples.vectorRead,dif_pos within,IdealSamples.decoder_apply]
  exact normalize_binary B IB RawBinary Openings binaryCapacity count fits fallback answer ⟨index,inside⟩

theorem normalize_binary_role_read (degree : ℕ) (role : Role)
    (fits : Fits binaryCapacity (roleKind degree role))
    (side : frontendSide role = some .binary) (fallback answer : Answer)
    (index : ℕ) (inside : index < FrontendSchedule.coordinates role) :
    Current.IdealSamples.vectorRead (IdealSamples.decoder B IB RawBinary Openings binaryCapacity .binary)
      (StrandSampling.normalize (factor B IB RawBinary Openings binaryCapacity (roleKind degree role) fits)
        fallback answer) index =
    Current.IdealSamples.vectorRead (IdealSamples.decoder B IB RawBinary Openings binaryCapacity .binary)
      answer index := by
  cases role <;> simp only [frontendSide,Option.some.injEq,reduceCtorEq] at side
  all_goals first
    | exact normalize_binary_read B IB RawBinary Openings binaryCapacity _ fits fallback answer index inside
    | (simp only [FrontendSchedule.coordinates,Nat.not_lt_zero] at inside)

omit [Fintype B] [DecidableEq B] [Fintype IB] [DecidableEq IB] [Fintype RawBinary] [Fintype Openings] in
theorem normalize_binary_role_nonzero (degree : ℕ) (role : Role)
    (fits : Fits binaryCapacity (roleKind degree role))
    (terminal : role.domain = .terminal) (fallback answer : Answer) :
    (StrandSampling.normalize (factor B IB RawBinary Openings binaryCapacity (roleKind degree role) fits)
      fallback answer) .binaryNonzero = answer .binaryNonzero := by
  cases role <;> simp only [Role.domain,reduceCtorEq] at terminal
  exact normalize_component B IB RawBinary Openings binaryCapacity .binaryNonzero fallback answer

end LfzkV2.Standalone.StrandRoleSampling
