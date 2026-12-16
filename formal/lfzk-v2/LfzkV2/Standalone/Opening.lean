import LfzkV2.Current.Opening
import LfzkV2.Standalone.ReplayPrefix
import LfzkV2.Standalone.BackendPositions

/-! The opening answer of the standalone replay (`Current.Opening`'s replay
section for one field). The ordered wire opening itself is reused. -/
noncomputable section
namespace LfzkV2.Standalone.OrderedOpening
open LfzkV2.Current

section Replay
variable {g : Standalone.Geometry} {F Auth Context Block C : Type}

/-- Read the opening answer from the verifier cache. The fallback only
totalizes incomplete caches; a completed replay always contains this answer. -/
def openingAnswer {count : ℕ} (fallback : C) (answers : Replay.VerifierState C count) : C :=
  if h : g.openingIndex.val < count then answers ⟨g.openingIndex.val,h⟩ else fallback

variable (e : Replay.Encoding g F Auth Context Block C) (initialLink : Digest)
  (proof : Replay.Output g F Auth)
  (H : Replay.Point g F Auth Context Block → Digest × C)

/-- Reconstruction uses exactly the one opening answer. -/
theorem openingAnswer_replay (fallback : C) :
    openingAnswer (g := g) fallback ((e.chain initialLink).replay proof H g.roles.length).answers =
      (H ((e.chain initialLink).point proof H g.openingIndex.val)).2 := by
  have hr := (e.chain initialLink).point_rank proof H (Nat.le_refl g.roles.length)
  change ((e.chain initialLink).replay proof H g.roles.length).point.rank = g.roles.length at hr
  have hlt : g.openingIndex.val <
      ((e.chain initialLink).replay proof H g.roles.length).point.rank := by
    rw [hr]
    exact g.openingIndex.isLt
  unfold openingAnswer
  rw [dif_pos hlt]
  exact e.replay_answer initialLink proof H g.roles.length (by rfl) ⟨_,hlt⟩

end Replay
end LfzkV2.Standalone.OrderedOpening
