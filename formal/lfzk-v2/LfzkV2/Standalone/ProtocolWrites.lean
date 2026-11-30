import LfzkV2.Current.ProtocolWrites
import LfzkV2.Standalone.FrontendSchedule
import LfzkV2.Standalone.ReplayBlocks
import LfzkV2.Standalone.Finite

/-! Fresh prover writes in the standalone schedule (`Current.ProtocolWrites`
for one field). These are logical views of existing writes, not new
serialized tags or additional rounds; `none` means no write. Every value comes
from the actual typed proof body. The message kinds and readers are reused. -/
namespace LfzkV2.Standalone
open LfzkV2.Current SumcheckV2
open Layered.Replay (Message)
open Current.ProtocolWrites (stageMessage)

namespace ProtocolWrites
variable {g : Standalone.Geometry} {F Auth : Type}

/-- Assertion and entry roles write no polynomial; they only consume
challenge coordinates. -/
def frontendMessages (body : Body g F Auth) : Role → Message F
  | .sumcheck .binary stage round => stageMessage body.binary stage (.round round)
  | .terminal .binary stage => stageMessage body.binary stage .cross
  | .combine .binary stage .. => stageMessage body.binary stage .claims
  | _ => .empty

def packingPair (body : Body g F Auth) : Option ((Fin g.packingDegree → F) × F) :=
  if h : g.packingDegree = 1 then none else
    some (by simpa only [PackingPayload, h, ↓reduceIte] using body.packing)

structure Fresh (g : Standalone.Geometry) (F : Type) where
  fingerprints : Option (F × F) := none
  packingU : Option (Fin g.packingDegree → F) := none
  packingA : Option F := none
  frontend : Message F := .empty
  responses : Option (Response g F) := none

/-- Bind-only messages are assigned to the next actual boundary: the
fingerprint responses precede the frontend's opening boundary. -/
def fresh (body : Body g F Auth) (i : Fin g.roles.length) : Fresh g F where
  fingerprints := if i.val = g.binaryStart then some body.fingerprints else none
  packingU := if g.roles.get i = .packing then (packingPair body).map Prod.fst else none
  packingA := if g.roles.get i = .batching then (packingPair body).map Prod.snd else none
  frontend := frontendMessages body (g.roles.get i)
  responses := if g.roles.get i = .opening then some body.binaryBackend.response else none

noncomputable instance freshFintype [Fintype F] : Fintype (Fresh g F) := by
  classical
  apply Fintype.ofInjective (fun writes : Fresh g F =>
    (writes.fingerprints,writes.packingU,writes.packingA,writes.frontend,writes.responses))
  intro a b h
  cases a
  cases b
  cases h
  rfl

end ProtocolWrites

namespace Replay.Encoding
variable {g : Standalone.Geometry} {F Auth Key Block C X : Type}
variable (e : Encoding g F Auth Key Block C)

/-- This equality holds before any verifier acceptance assumption. It fixes
the complete written block using strict earlier answers. -/
theorem readAt_replay (initialLink : Digest) (proof : Output g F Auth)
    (H : Point g F Auth Key Block → Digest × C) (n : ℕ) (hn : n ≤ g.roles.length)
    (i : Fin g.roles.length) (hi : i.val ≤ n) (read : Block → Option X) :
    ((e.chain initialLink).point proof H n).readAt i.val read =
      read (e.block proof i (fun j => (H ((e.chain initialLink).point proof H j.val)).2)) := by
  unfold Input.readAt
  rw [e.point_atRank initialLink proof H n i.val hn hi]
  simp only [Option.bind_some]
  rw [e.point_block initialLink proof H i]
  rfl

variable {Base : Type}
variable (earlier : Encoding g F Auth Key (Base × ProtocolWrites.Fresh g F) C)

/-- Fill the prover-write component from the actual body. Bind-only public
metadata retains its earlier encoder. -/
def withProtocolWrites : Encoding g F Auth Key (Base × ProtocolWrites.Fresh g F) C where
  context := earlier.context
  block proof i past := ((earlier.block proof i past).1, ProtocolWrites.fresh proof.body i)

end Replay.Encoding
end LfzkV2.Standalone
