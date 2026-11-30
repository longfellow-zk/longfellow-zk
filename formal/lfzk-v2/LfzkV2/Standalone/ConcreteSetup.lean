import LfzkV2.Current.ConcreteSetup
import LfzkV2.Standalone.StatementCompiler
import LfzkV2.Standalone.WireBlocks
import LfzkV2.Standalone.CertifiedProfile
import LfzkV2.Standalone.ApplicationSetup

/-! Public dimensions of the standalone runtime for any certified one-field
profile (`Current.ConcreteSetup` for one field; there the profile is fixed to
rate 1/7). The trusted inputs are the field's evaluation nodes and the
circuit topology. Row counts, logical coordinates, zero values and wire-format
counts are computed here rather than independently supplied to the verifier. -/
noncomputable section
namespace LfzkV2.Standalone.ConcreteSetup
open LfzkV2.Current
open Standalone.ApplicationSetup
open Current.Application (FieldBackend)
open scoped Classical

variable (c : Standalone.CertifiedProfile)

/-- Witness slots per row: the row dimension minus the random prefix. -/
def width : ℕ := c.k - c.t

/-- The two selector masks follow the original frontend cells. -/
def rows (cells : ℕ) : ℕ := (cells+2+width c-1)/width c

variable {c} (ht : c.t < c.k)

include ht in
theorem width_pos : 0 < width c := by unfold width; omega

include ht in
theorem rows_capacity (cells : ℕ) : cells+2 ≤ rows c cells*width c := by
  have hw := width_pos ht
  have h := Nat.mod_add_div (cells+2+width c-1) (width c)
  have hm := Nat.mod_lt (cells+2+width c-1) hw
  dsimp only [rows]
  rw [Nat.mul_comm]
  omega

include ht in
/-- Prefix masks, logical cells and oracle columns occupy consecutive
positions, in precisely that order. -/
def positionIndex : LigeroFamily.Position c.t (width c) c.n ≃ Fin (c.k+c.n) :=
  ((Equiv.sumCongr finSumFinEquiv (Equiv.refl _)).trans finSumFinEquiv).trans
    (finCongr (by unfold width; omega))

theorem columns_bound : 2*c.k+c.s ≤ c.n := by
  have h := c.large_le_active
  have h' := c.active_le_columns
  have hm := le_max_right (c.k+2*c.s+1) (2*c.k+c.s)
  omega

include ht in
/-- The backend of one field from its ordered evaluation nodes, supplied by
the field implementation, and the actual committed cell count. -/
def backend {F : Type} [Field F] (nodes : Fin (c.k+c.n) ↪ F) (cells : ℕ) :
    FieldBackend F c.k c.s c.n c.t where
  backend := {
    q := width c
    r := c.t
    w := width c
    n := c.n
    nw := rows c cells
    nq := 0
    s := c.s
    t := c.t
    Equations := Fin 0
    equationsFinite := inferInstance
    equationsDecidable := inferInstance
    domain := ⟨nodes ∘ positionIndex ht,nodes.injective.comp (positionIndex ht).injective⟩
    layout := LigeroFamily.ConstraintLayout.identity (width c)
    primary_le := by have := columns_bound (c := c); unfold width; omega
    query_le := by have := columns_bound (c := c); omega }
  dimension := by change c.t + width c = c.k; unfold width; omega
  batching := rfl
  columns := rfl
  openings := rfl
  linearOnly := rfl

variable {B : Type} [Field B] [Algebra (ZMod 2) B]
variable (binary : BinaryPublic B)

include ht in
/-- The frontend role list is derived from the trusted topology's plan; the
remaining geometry is the profile and the actual committed cells. -/
def geometry (frontend : Frontend) : Standalone.Geometry where
  binary := frontend
  binaryCells := binary.cells
  packingDegree := binary.degree
  packingNontrivial := binary.degree_gt
  rowDimension := c.k
  maskingDegree := c.s
  columns := c.n
  openings := c.t
  openingsPositive := c.query_pos
  openings_lt := ht
  openings_le := by have := columns_bound (c := c); omega
  responseFits := by have := columns_bound (c := c); omega
  productFits := by have := columns_bound (c := c); omega

@[simp] theorem geometry_dataRows (frontend : Frontend) :
    (geometry ht binary frontend).dataRows = rows c binary.cells := rfl

/-- Only ordinary machine-size bounds remain: public allocation limits. -/
def shape {F' : Type} (frontend : Frontend) (field : F' ≃ B)
    (privateFits : binary.nPrivate < 2^64) (degreeFits : binary.degree < 2^64)
    (responseFits : c.k+c.s < 2^64) (productFits : 2*c.k < 2^64) :
    WireBlocks.Shape (geometry ht binary frontend) F' where
  binaryPublic := binary.nPublic
  packingInputs := binary.nPrivate
  binary128Packing := true
  zero := field.symm 0
  sliceFits := by
    intro count h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact privateFits
    · exact degreeFits
    · exact responseFits
    · exact productFits

include ht in
/-- Public capacity validation succeeds for the constructed backend. -/
def addresses {F : Type} [Field F] (nodes : Fin (c.k+c.n) ↪ F) :
    Fin (binary.cells+2) ↪ (Fin (backend ht nodes binary.cells).backend.nw ×
      Fin (backend ht nodes binary.cells).backend.q) :=
  CellLayout.primary (width_pos ht) (rows_capacity ht binary.cells)

theorem addresses_eq {F : Type} [Field F] (nodes : Fin (c.k+c.n) ↪ F) :
    StatementCompiler.addresses (backend ht nodes binary.cells) binary.cells =
      some (addresses ht binary nodes) := by
  unfold StatementCompiler.addresses
  rw [dif_pos]
  · rfl
  · exact ⟨width_pos ht,rows_capacity ht binary.cells⟩

end LfzkV2.Standalone.ConcreteSetup
