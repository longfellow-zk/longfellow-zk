import LfzkV2.Current.FrontendBody
import LfzkV2.Standalone.Messages

/-! Decode the standalone body's frontend payload (`Current.FrontendBody.ofBody`
for one field). The stage readers and their shape lemmas are reused. -/
namespace LfzkV2.Standalone.FrontendBody
open LfzkV2.Current

/-- Fix the frontend and messages to the actual complete-body field. -/
def ofBody {g : Standalone.Geometry} {E F Authentication : Type} {out input : ℕ}
    (circuit : Layered.Circuit F out input) (body : Body g E Authentication) (field : E → F) :
    Option (Layered.Replay.Payload circuit) :=
  Current.FrontendBody.decode field circuit g.binary body.binary

end LfzkV2.Standalone.FrontendBody
