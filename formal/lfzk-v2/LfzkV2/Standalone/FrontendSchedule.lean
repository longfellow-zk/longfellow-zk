import LfzkV2.Current.FrontendSchedule
import LfzkV2.Standalone.Schedule

/-! The frontend window of the standalone schedule (`Current.FrontendSchedule`'s
`Geometry` block for one field). The plan and stage-role machinery is reused;
only the frontend's position changes: it follows the fingerprint boundary. -/
namespace LfzkV2.Standalone.Geometry
open LfzkV2.Current

/-- The frontend's sumcheck follows the fingerprint boundary. -/
def binaryStart (_g : Standalone.Geometry) : ℕ := 1

def binaryIndex (g : Standalone.Geometry) (i : Fin (g.binary.roles .binary).length) :
    Fin g.roles.length :=
  ⟨g.binaryStart+i.val,by
    have h := g.roles_length
    have hi := i.isLt
    dsimp only [binaryStart]
    omega⟩

theorem binary_role_get (g : Standalone.Geometry) (i : Fin (g.binary.roles .binary).length) :
    g.roles.get (g.binaryIndex i) = (g.binary.roles .binary).get i := by
  have hget : g.roles[g.binaryStart+i.val]? = some ((g.binary.roles .binary).get i) := by
    have hr : g.roles = [.fingerprint] ++ (g.binary.roles .binary ++
        (if g.packingDegree = 1 then [] else [.packing]) ++ [.batching,.opening]) := by
      rw [g.roles_eq]
      simp only [List.append_assoc]
    rw [hr,List.getElem?_append_right (by change 1 ≤ 1+i.val; omega)]
    simp only [binaryStart,List.length_singleton,Nat.add_sub_cancel_left]
    simp only [List.append_assoc]
    rw [List.getElem?_append_left i.isLt]
    exact List.getElem?_eq_getElem i.isLt
  have h := List.getElem?_eq_getElem (l := g.roles) (g.binaryIndex i).isLt
  exact Option.some.inj (h.symm.trans hget)

theorem binaryStart_pos (g : Standalone.Geometry) : 0 < g.binaryStart := by
  change 0 < 1; decide

theorem binary_window (g : Standalone.Geometry) :
    g.binaryStart+(g.binary.roles .binary).length ≤ g.roles.length := by
  have h := g.roles_length
  unfold binaryStart
  omega

end LfzkV2.Standalone.Geometry
