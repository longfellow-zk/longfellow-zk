import LfzkV2.Current.FingerprintRows
import LfzkV2.Standalone.JointResponse
import LfzkV2.Standalone.Selection

/-! Recovering the complete backend witness recovers the early selected
frontend cells (`Current.BackendSelection` for one field). Several backend
lifts may have the same projected cells; the selection list is their image,
so such lifts introduce no extra list factor. -/
noncomputable section
namespace LfzkV2.Standalone.BackendSelection
open RecursivePolygero NonrecursiveFS Counting SumcheckV2 WitnessSelection LfzkV2.Current
open scoped Classical

variable {k s n t : ℕ} (P : Joint.Participant k s n t)
variable {SlotB IB : Type} [Fintype IB] [DecidableEq IB]

/-- Outside the already-counted recovery, outside-list and selection events,
the selected cells exist and all frontend rows hold on their recovered lift. -/
theorem recovered_selected
    (frontB : List (LinearRow SlotB P.Carrier))
    (primaryB : SlotB → Fin P.backend.nw × Fin P.backend.q)
    (dataB : IB → SlotB) (maskB : Fin 2 → SlotB)
    (coinsB : Coins P.Carrier IB) (targetB : P.Carrier × P.Carrier)
    (eqB : P.backend.Equations ≃ Fin (frontB ++ FingerprintRows.rows dataB maskB coinsB targetB).length)
    (W : JointResponse.Oracle P) (c : JointResponse.Coin P) (a : JointResponse.Response P)
    (cutoff : ℕ) :
    let σ : JointResponse.Statement P :=
      FingerprintRows.statement P.backend frontB primaryB dataB maskB coinsB targetB eqB
    let viewB := FingerprintRows.view P.backend primaryB dataB maskB
    let ctx : Selection.Context P.Carrier IB := {
      list := (committedCandidates P.backend W cutoff).image viewB
      coins := coinsB, response := targetB }
    ¬ JointResponse.failure P σ W c a →
    ¬ decodedOutsideList P.backend σ W c a cutoff →
    ¬ ctx.Collision →
    ∃ gB, scanRecoverAt P.backend σ W c a = some gB ∧
      ctx.extract = some (viewB gB) ∧
      RowsHold frontB (Backend.read ((tupleCounts P.backend).witness gB) ∘ Backend.linearAddress primaryB) := by
  intro σ viewB ctx hfail houtside hcollision
  obtain ⟨gB,hB⟩ : ∃ gB, scanRecoverAt P.backend σ W c a = some gB := by
    cases h : scanRecoverAt P.backend σ W c a with
    | none => exact (hfail h).elim
    | some g => exact ⟨g,rfl⟩
  have hmem : gB ∈ committedCandidates P.backend W cutoff := by
    by_contra h
    exact houtside ⟨gB,hB,h⟩
  have hb := FingerprintRows.decoded_view P.backend frontB primaryB dataB maskB coinsB targetB eqB
    W c a gB hB
  refine ⟨gB,hB,?_,hb.1⟩
  exact ctx.extract_of_match (viewB gB) hcollision ⟨Finset.mem_image.mpr ⟨gB,hmem,rfl⟩,hb.2⟩

/-- At a complete frontend layout, late authentication either identifies the
early selected cells and proves all their frontend rows, or encounters one
of the backend, outside-list or selection events. -/
theorem extraction_reduction
    (frontB : List (LinearRow SlotB P.Carrier))
    (primaryB : SlotB → Fin P.backend.nw × Fin P.backend.q)
    (layoutB : (IB ⊕ Fin 2) ≃ SlotB)
    (coinsB : Coins P.Carrier IB) (targetB : P.Carrier × P.Carrier)
    (eqB : P.backend.Equations ≃ Fin
      (frontB ++ FingerprintRows.rows (fun i => layoutB (.inl i))
        (fun j => layoutB (.inr j)) coinsB targetB).length)
    (W : JointResponse.Oracle P) (c : JointResponse.Coin P) (a : JointResponse.Response P)
    (cutoff : ℕ) :
    let dataB := fun i => layoutB (.inl i)
    let maskB := fun j => layoutB (.inr j)
    let σ : JointResponse.Statement P :=
      FingerprintRows.statement P.backend frontB primaryB dataB maskB coinsB targetB eqB
    let ctx : Selection.Context P.Carrier IB := {
      list := (committedCandidates P.backend W cutoff).image
        (FingerprintRows.view P.backend primaryB dataB maskB)
      coins := coinsB, response := targetB }
    (∃ w, ctx.extract = some w ∧ RowsHold frontB (FingerprintRows.realize layoutB w)) ∨
    JointResponse.failure P σ W c a ∨
    decodedOutsideList P.backend σ W c a cutoff ∨ ctx.Collision := by
  intro dataB maskB σ ctx
  classical
  by_cases hf : JointResponse.failure P σ W c a
  · exact Or.inr (Or.inl hf)
  by_cases hb : decodedOutsideList P.backend σ W c a cutoff
  · exact Or.inr (Or.inr (Or.inl hb))
  by_cases hc : ctx.Collision
  · exact Or.inr (Or.inr (Or.inr hc))
  obtain ⟨gB,_,hs,hrows⟩ := recovered_selected P frontB primaryB dataB maskB coinsB targetB eqB
    W c a cutoff hf hb hc
  exact Or.inl ⟨_,hs,(FingerprintRows.rows_realized layoutB frontB _).mpr hrows⟩

end LfzkV2.Standalone.BackendSelection
