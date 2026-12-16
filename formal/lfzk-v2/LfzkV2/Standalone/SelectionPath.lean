import LfzkV2.Standalone.SelectionReplay
import LfzkV2.Standalone.ReplayPrefix

/-! Fingerprint responses are bound in the first boundary after selection's
coefficient query (`Current.SelectionPath` for one field). Every later
preimage contains that same boundary, which identifies one selected candidate
along the entire accepted path, including the late backend statement. -/
noncomputable section
namespace LfzkV2.Standalone.Selection
open WitnessSelection LfzkV2.Current

variable {roles : List Role} {Key Block Link Body C Oracle B IB : Type}
variable [Field B] [DecidableEq B] [Fintype IB]

/-- The decoder reads the already bound fingerprint-response prefix. A
malformed preimage missing it receives a fixed default. -/
def responsesAt (decode : Input roles Key Block Link Body → B × B)
    (fallback : B × B) (point : Input roles Key Block Link Body) : B × B :=
  (point.atRank 1).map decode |>.getD fallback

variable {g : Standalone.Geometry} {F Authentication Context : Type}

/-- A path identity: the same list, coefficients and response at every later
query, derived from the actual replay. -/
theorem atPoint_replay
    (e : Replay.Encoding g F Authentication Context Block C)
    (initialLink : Digest) (proof : Replay.Output g F Authentication)
    (H : Replay.Point g F Authentication Context Block → Digest × C)
    (lists : Context → Oracle → Finset (WitnessSelection.Candidate B IB))
    (decode : C → Coins B IB)
    (responses : Replay.Point g F Authentication Context Block → B × B)
    (fallback : B × B)
    (oracle : (Replay.Point g F Authentication Context Block → Digest × C) → Context → Oracle)
    (n : ℕ) (hn : n ≤ g.roles.length) (hpos : 0 < n) :
    atPoint lists decode (responsesAt responses fallback) oracle
        ((e.chain initialLink).point proof H n) H =
      (Selection.Context.mk (lists (e.context proof) (oracle H (e.context proof)))
        (decode (H ((e.chain initialLink).point proof H 0)).2)
        (responses ((e.chain initialLink).point proof H 1))).extract := by
  have hr := (e.chain initialLink).point_rank proof H hn
  change Input.rank _ = n at hr
  have ha : ((e.chain initialLink).point proof H n).priorAnswers H
      ⟨0,by rw [hr]; exact hpos⟩ = (H ((e.chain initialLink).point proof H 0)).2 := by
    exact congrArg (fun p => (H p).2) (e.point_priorPoints initialLink proof H n hn ⟨0,hpos⟩)
  unfold atPoint
  rw [dif_pos (show 0 < ((e.chain initialLink).point proof H n).rank by omega)]
  rw [ha, e.point_context initialLink proof H n]
  unfold responsesAt
  rw [e.point_atRank initialLink proof H n 1 hn (by omega)]
  rfl

/-- The frontend and backend reconstruct the very same selected cells. -/
theorem atPoint_replay_same
    (e : Replay.Encoding g F Authentication Context Block C)
    (initialLink : Digest) (proof : Replay.Output g F Authentication)
    (H : Replay.Point g F Authentication Context Block → Digest × C)
    (lists : Context → Oracle → Finset (WitnessSelection.Candidate B IB))
    (decode : C → Coins B IB)
    (responses : Replay.Point g F Authentication Context Block → B × B)
    (fallback : B × B)
    (oracle : (Replay.Point g F Authentication Context Block → Digest × C) → Context → Oracle)
    (n m : ℕ) (hn : n ≤ g.roles.length) (hm : m ≤ g.roles.length)
    (hnpos : 0 < n) (hmpos : 0 < m) :
    atPoint lists decode (responsesAt responses fallback) oracle
        ((e.chain initialLink).point proof H n) H =
      atPoint lists decode (responsesAt responses fallback) oracle
        ((e.chain initialLink).point proof H m) H :=
  (atPoint_replay e initialLink proof H lists decode responses fallback oracle n hn hnpos).trans
    (atPoint_replay e initialLink proof H lists decode responses fallback oracle m hm hmpos).symm

end LfzkV2.Standalone.Selection
