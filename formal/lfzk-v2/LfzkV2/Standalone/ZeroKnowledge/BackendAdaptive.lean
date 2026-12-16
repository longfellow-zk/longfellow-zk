import LfzkV2.Current.ZeroKnowledge.BackendAdaptiveCorrection
import LfzkV2.Current.ZeroKnowledge.BackendAdaptiveSelection
import LfzkV2.Current.Opening
import LfzkV2.Current.OpeningBody
import LfzkV2.Standalone.ConcreteSetup

/-! Exact simulation at the actual response-selected backend opening, for
one field (`Current.ZeroKnowledge.Backend.Adaptive` of `BackendAdaptiveJoint`,
with the profile data of `BackendProfile` and `BackendAdaptiveProfile`, for
one field and any certified profile).

Fix the public frontend, ghost tree, and actual SHA oracle. All
equation-batching scalars and row-batching polynomials are read before H and
Z; they are fixed parameters here. The only adaptive operation is the opening
reader, applied after the complete response.

The public simulator samples one reference tape, computes that response, and
runs that same reader. Its public correction-normalization equivalence then
supplies the selected columns while preserving H and Z. A failed reader
remains a failed reader. The witness-dependent equivalence occurs only in
the proof of equality of distributions, never in the simulator. -/
noncomputable section
namespace LfzkV2.Standalone.ZeroKnowledge.Backend
open LfzkV2.Current LfzkV2.Current.ZeroKnowledge
open Polynomial LigeroFamily RecursivePolygero.Local
open scoped Classical

namespace Adaptive
variable {F : Type} [Field F] [Fintype F] {r w n nw s : ℕ}
variable (G : PolygeroZk.Geometry F r w 0 n) {E : Type} [Fintype E]

abbrev Tape := Current.ZeroKnowledge.Backend.Tape G nw s
abbrev Responses := LigeroPayload F (r+w) s
abbrev Opened (Q : QuerySet n r) := Polygero.Opening F nw 0 n r Q

/-- Retain the reader's complete result, including an ordered query vector
or additional state. The algebra uses only its underlying coordinate set. -/
abbrev Output {Selection : Type} (queryOf : Selection → QuerySet n r) :=
  Responses (F := F) (r := r) (w := w) (s := s) ×
    Option ((choice : Selection) × Opened (F := F) (nw := nw) (queryOf choice))

variable (reference : QuerySet n r) (pivot : Fin w)
variable (statement : ConstraintSystem F nw 0 w E) (coin : Polygero.Coin F E nw 0 s)

def publicResponse (Q : QuerySet n r) (tape : Tape (nw := nw) (s := s) G) :
    Responses (F := F) (r := r) (w := w) (s := s) :=
  (Current.ZeroKnowledge.Backend.simulate G Q pivot statement coin tape).2

omit [Fintype F] in
theorem normalize_response (selected : QuerySet n r) (tape : Tape (nw := nw) (s := s) G) :
    publicResponse G pivot statement coin selected
        (Current.ZeroKnowledge.Backend.Adaptive.normalize G statement coin reference selected pivot tape) =
      publicResponse G pivot statement coin reference tape :=
  Current.ZeroKnowledge.Backend.Adaptive.normalize_payload G statement coin reference selected pivot tape

def publicOpened (Q : QuerySet n r) (tape : Tape (nw := nw) (s := s) G) : Opened (F := F) (nw := nw) Q :=
  (Current.ZeroKnowledge.Backend.simulate G Q pivot statement coin tape).1

variable {Selection : Type} (queryOf : Selection → QuerySet n r)
variable (select : Responses (F := F) (r := r) (w := w) (s := s) → Option Selection)

/-- The selector can be the actual SHA/PRF opening reader at any fixed
oracle. No challenge row is independently sampled or overwritten. -/
def simulate (tape : Tape (nw := nw) (s := s) G) : Output (F := F) (w := w) (nw := nw) (s := s) queryOf :=
  let response := publicResponse G pivot statement coin reference tape
  (response,(select response).map fun choice =>
    ⟨choice,publicOpened G pivot statement coin (queryOf choice)
      (Current.ZeroKnowledge.Backend.Adaptive.normalize G statement coin reference (queryOf choice) pivot tape)⟩)

variable (cells : Current.ZeroKnowledge.Backend.Cells F nw w)

def honestResponse (tape : Tape (nw := nw) (s := s) G) : Responses (F := F) (r := r) (w := w) (s := s) :=
  PolygeroZk.payload G G.positive statement coin (Current.ZeroKnowledge.Backend.messages cells) tape

def honest (tape : Tape (nw := nw) (s := s) G) : Output (F := F) (w := w) (nw := nw) (s := s) queryOf :=
  let response := honestResponse G statement coin cells tape
  (response,(select response).map fun choice =>
    ⟨choice,(Current.ZeroKnowledge.Backend.real G (queryOf choice) cells statement coin tape).1⟩)

variable (satisfied : statement.Satisfies (Current.ZeroKnowledge.Backend.logical cells))

/-- First use the existing fixed-opening algebraic coupling, then return
to the public reference response fiber. Neither operation changes H or Z. -/
def referenceCoupling (selected : QuerySet n r) :
    Tape (nw := nw) (s := s) G ≃ Tape (nw := nw) (s := s) G :=
  (Current.ZeroKnowledge.Backend.coupling G selected pivot cells statement satisfied coin).trans
    (Current.ZeroKnowledge.Backend.Adaptive.normalize G statement coin reference selected pivot).symm

theorem referenceCoupling_response (selected : QuerySet n r) (tape : Tape (nw := nw) (s := s) G) :
    publicResponse G pivot statement coin reference
        (referenceCoupling G reference pivot statement coin cells satisfied selected tape) =
      honestResponse G statement coin cells tape := by
  have normalized := normalize_response G reference pivot statement coin selected
    ((Current.ZeroKnowledge.Backend.Adaptive.normalize G statement coin reference selected pivot).symm
      (Current.ZeroKnowledge.Backend.coupling G selected pivot cells statement satisfied coin tape))
  rw [Equiv.apply_symm_apply] at normalized
  change publicResponse G pivot statement coin reference
    ((Current.ZeroKnowledge.Backend.Adaptive.normalize G statement coin reference selected pivot).symm
      (Current.ZeroKnowledge.Backend.coupling G selected pivot cells statement satisfied coin tape)) = _
  rw [← normalized]
  exact congrArg Prod.snd
    (Current.ZeroKnowledge.Backend.coupling_view G selected pivot cells statement satisfied coin tape)

def adaptiveCoupling : Tape (nw := nw) (s := s) G ≃ Tape (nw := nw) (s := s) G :=
  Current.ZeroKnowledge.Backend.Adaptive.selectionEquiv (honestResponse G statement coin cells)
    (publicResponse G pivot statement coin reference)
    (fun response => ((select response).map queryOf).getD reference)
    (referenceCoupling G reference pivot statement coin cells satisfied)
    (referenceCoupling_response G reference pivot statement coin cells satisfied)

theorem adaptiveCoupling_view (tape : Tape (nw := nw) (s := s) G) :
    simulate G reference pivot statement coin queryOf select
        (adaptiveCoupling G reference pivot statement coin queryOf select cells satisfied tape) =
      honest G statement coin queryOf select cells tape := by
  let response := honestResponse G statement coin cells tape
  let chosen := ((select response).map queryOf).getD reference
  have same := referenceCoupling_response G reference pivot statement coin cells satisfied chosen tape
  change publicResponse G pivot statement coin reference
    (referenceCoupling G reference pivot statement coin cells satisfied chosen tape) = response at same
  unfold simulate honest
  rw [show adaptiveCoupling G reference pivot statement coin queryOf select cells satisfied tape =
      referenceCoupling G reference pivot statement coin cells satisfied chosen tape from rfl,same]
  dsimp only
  refine Prod.ext (by rfl) ?_
  cases decision : select response with
  | none => rfl
  | some choice =>
      have chosenQuery : chosen = queryOf choice := by
        simp only [chosen,decision,Option.map_some,Option.getD_some]
      rw [chosenQuery]
      change some (⟨choice,publicOpened G pivot statement coin (queryOf choice)
          (Current.ZeroKnowledge.Backend.Adaptive.normalize G statement coin reference (queryOf choice) pivot
            ((Current.ZeroKnowledge.Backend.Adaptive.normalize G statement coin reference (queryOf choice) pivot).symm
              (Current.ZeroKnowledge.Backend.coupling G (queryOf choice) pivot cells statement satisfied coin tape)))⟩ :
          (choice : Selection) × Opened (F := F) (nw := nw) (queryOf choice)) = _
      rw [Equiv.apply_symm_apply]
      exact congrArg (fun view : Current.ZeroKnowledge.Backend.View (F := F) w nw s (queryOf choice) =>
        some (⟨choice,view.1⟩ : (choice : Selection) × Opened (F := F) (nw := nw) (queryOf choice)))
        (Current.ZeroKnowledge.Backend.coupling_view G (queryOf choice) pivot cells statement satisfied coin tape)

include satisfied in
/-- Exact equality of the full response-selected view, including the failure
branch, under every further deterministic observation. Fixed SHA replay,
authentication preparation and later observer state can all be part of that
observation. -/
theorem sameDistribution {Observed : Type} [DecidableEq Observed]
    (observe : Output (F := F) (w := w) (nw := nw) (s := s) queryOf → Observed) :
    SameDistribution
      (fun tape => observe (honest G statement coin queryOf select cells tape))
      (fun tape => observe (simulate G reference pivot statement coin queryOf select tape)) := by
  apply sameDistribution_of_equiv
    (adaptiveCoupling G reference pivot statement coin queryOf select cells satisfied)
  intro tape
  exact congrArg observe
    (adaptiveCoupling_view G reference pivot statement coin queryOf select cells satisfied tape).symm

end Adaptive

/-! The certified profile's geometry. H and Z are evaluated on their actual
oracle-prefix nodes; they are not serialized as monomial coefficients. An
arbitrary supplied ordering of Q handles the runtime's without-replacement
query order without changing the underlying simulator. -/
section Profile
variable {F : Type} [Field F] {c : Standalone.CertifiedProfile}

def profileGeometry (ht : c.t < c.k) (hdeg : 2*c.t-1 ≤ c.k) (nodes : Fin (c.k+c.n) ↪ F) :
    PolygeroZk.Geometry F c.t (ConcreteSetup.width c) 0 c.n where
  domain := (ConcreteSetup.backend ht nodes 0).backend.domain
  k_le_n := by have := ConcreteSetup.columns_bound (c := c); unfold ConcreteSetup.width; omega
  productSlots := ⟨Fin.elim0,by intro a; exact Fin.elim0 a⟩
  short_positive := by have := c.query_pos; omega
  product_degree := by unfold ConcreteSetup.width; omega

abbrev ProfileTape (ht : c.t < c.k) (hdeg : 2*c.t-1 ≤ c.k) (nodes : Fin (c.k+c.n) ↪ F) (cells : ℕ) :=
  Current.ZeroKnowledge.Backend.Tape (profileGeometry ht hdeg nodes) (ConcreteSetup.rows c cells) c.s

def physicalRows {Q : QuerySet c.n c.t} {rows : ℕ}
    (order : Fin c.t ≃ ↥Q.coordinates)
    (view : Current.ZeroKnowledge.Backend.View (F := F) (ConcreteSetup.width c) rows c.s Q) :
    Fin (rows+3) → Fin c.t → F := fun row query =>
  (Current.OpeningBody.leafEquiv F rows).symm (view.1.1 (order query),view.1.2 (order query)) row

def responseSamples (nodes : Fin (c.k+c.n) ↪ F) {Q : QuerySet c.n c.t} {rows : ℕ}
    (view : Current.ZeroKnowledge.Backend.View (F := F) (ConcreteSetup.width c) rows c.s Q) :
    (Fin (c.k+c.s) → F) × (Fin (2*c.k) → F) :=
  (fun i => (view.2.primary : F[X]).eval (nodes ⟨c.k+i.val,by
      have := i.isLt; have := ConcreteSetup.columns_bound (c := c); omega⟩),
    fun i => (view.2.arithmetic : F[X]).eval (nodes ⟨c.k+i.val,by
      have := i.isLt; have := ConcreteSetup.columns_bound (c := c); omega⟩))

/-- A fixed reference opening: the first `t` of the `n` columns, as an
unordered query set. -/
def referenceIndices (ht : c.t < c.k) : Fin c.t ↪ Fin c.n where
  toFun i := ⟨i.val,by have := i.isLt; have := ConcreteSetup.columns_bound (c := c); omega⟩
  inj' _ _ equal := Fin.ext (congrArg (fun i : Fin c.n => i.val) equal)

def reference (ht : c.t < c.k) : QuerySet c.n c.t := OrderedOpening.query (referenceIndices ht)

end Profile
end LfzkV2.Standalone.ZeroKnowledge.Backend
