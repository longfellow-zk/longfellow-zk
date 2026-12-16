import LfzkV2.Current.Schedule

/-! The query schedule of the standalone v2 verifier (`ZkProver`, `ZkVerifier`):
one GF(2^128) participant, no adapter and no second frontend. It reuses the
boundary kinds, roles and actions of `Current.Schedule`; only the geometry and
the action list change. As there, a query is one transcript boundary. -/
namespace LfzkV2.Standalone
open LfzkV2.Current

structure Geometry where
  binary : Frontend
  binaryCells : ℕ
  packingDegree : ℕ
  /-- The binary participant packs more than one cell per element, so a
  packing message precedes the batching boundary (transcript I7). -/
  packingNontrivial : 1 < packingDegree
  rowDimension : ℕ
  maskingDegree : ℕ
  columns : ℕ
  openings : ℕ
  openingsPositive : 0 < openings
  openings_lt : openings < rowDimension
  openings_le : openings ≤ columns
  responseFits : rowDimension + maskingDegree ≤ columns
  productFits : 2 * rowDimension ≤ columns

/-- Rows of the Polygero statement: the frontend's terminal rows, the packing
rows and the two fingerprint rows. -/
def Geometry.affineRows (g : Geometry) : ℕ :=
  g.binary.stages.length + (if g.packingDegree = 1 then 1 else 2) + 2

/-- Every ordinary row reserves `openings` masking coordinates. The two
fingerprint masks are witness cells; Polygero's three row masks are separate. -/
def Geometry.dataRows (g : Geometry) : ℕ :=
  (g.binaryCells + 2 + (g.rowDimension - g.openings) - 1) / (g.rowDimension - g.openings)

def Geometry.batchedRows (g : Geometry) : ℕ := g.dataRows + 2

/-- Verifier chronology: the statement and commitment, the fingerprints, the
frontend, packing, then the Polygero batching and opening and the final seal. -/
def Geometry.actions (g : Geometry) : List Action :=
  [.bind .setup, .query .fingerprint, .bind .fingerprints, .bind (.frontend .binary)] ++
  (g.binary.roles .binary).map Action.query ++ packingActions g.packingDegree ++
  [.query .batching, .query .opening, .finalSeal]

def Geometry.roles (g : Geometry) : List Role := g.actions.filterMap Action.queryRole

theorem Geometry.roles_eq (g : Geometry) :
    g.roles = [.fingerprint] ++ g.binary.roles .binary ++
      (if g.packingDegree = 1 then [] else [.packing]) ++ [.batching, .opening] := by
  by_cases h : g.packingDegree = 1 <;>
    simp [roles, actions, packingActions, h, Action.queryRole, List.filterMap_map]

/-- Three non-frontend boundaries, plus packing. The final seal adds a
strand-node hash and a PRF hash and is counted separately. -/
theorem Geometry.roles_length (g : Geometry) :
    g.roles.length = (g.binary.roles .binary).length +
      (if g.packingDegree = 1 then 0 else 1) + 3 := by
  rw [g.roles_eq]
  by_cases h : g.packingDegree = 1 <;> simp [h]

/-- Every boundary of the standalone schedule belongs to the binary side or
to the backend; no prime or adapter role occurs. -/
theorem Geometry.no_prime (g : Geometry) {role : Role} (h : role ∈ g.roles) :
    frontendSide role ≠ some .prime ∧ role ≠ .conversion ∧ role ≠ .rowBatching := by
  have hfrontend : ∀ r ∈ g.binary.roles .binary,
      frontendSide r = some .binary ∧ r ≠ .conversion ∧ r ≠ .rowBatching := by
    intro r hr
    rcases Frontend.mem_roles hr with rfl | ⟨i, hi⟩
    · rcases Frontend.opening_cases .binary g.binary with ⟨_, h⟩ | ⟨_, h⟩ <;>
        rw [h] <;> simp [frontendSide]
    · rcases Stage.mem_roles hi with ⟨_, _, rfl⟩ | rfl | rfl <;> simp [frontendSide]
  rw [g.roles_eq] at h
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with ((rfl | h) | h) | rfl | rfl
  · simp [frontendSide]
  · obtain ⟨h1, h2, h3⟩ := hfrontend _ h
    exact ⟨by simp [h1], h2, h3⟩
  · split at h
    · simp at h
    · simp only [List.mem_singleton] at h
      subst h
      simp [frontendSide]
  · simp [frontendSide]
  · simp [frontendSide]

end LfzkV2.Standalone
