import LfzkV2.Current.RuntimeShape
import LfzkV2.Standalone.ApplicationViews

/-! Role positions of the fixed standalone schedule (`Current.RuntimeShape`
for one field). The side lemmas `stage_side` and `frontend_side` are reused. -/
noncomputable section
namespace LfzkV2.Standalone.RuntimeShape
open LfzkV2.Current

theorem packing_get (g : Standalone.Geometry) (nontrivial : g.packingDegree ≠ 1) :
    g.roles[ApplicationPrefix.packingIndex g]? = some .packing := by
  let leading := [.fingerprint] ++ g.binary.roles .binary
  have hlength : leading.length = ApplicationPrefix.packingIndex g := by
    simp only [leading,List.length_append,List.length_cons,List.length_nil,
      ApplicationPrefix.packingIndex,Geometry.binaryStart]
  have hroles : g.roles = leading ++ [.packing,.batching,.opening] := by
    rw [g.roles_eq]
    simp only [leading,if_neg nontrivial,List.append_assoc]
    rfl
  rw [hroles,List.getElem?_append_right (by rw [hlength]),hlength,Nat.sub_self]
  rfl

end LfzkV2.Standalone.RuntimeShape
