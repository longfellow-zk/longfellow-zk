import LfzkV2.Standalone.ZeroKnowledge.CompleteFrontend

/-! Store the public frontend simulator's actual messages in the complete
standalone body (`Current.ZeroKnowledge.CompleteFrontendBody` for one field).
Backend arrays and authentication are placeholders until the public affine
statement and shared opening sample have been read. -/
noncomputable section
namespace LfzkV2.Standalone.ZeroKnowledge.CompleteFrontendBody
open LfzkV2.Current LfzkV2.Current.ZeroKnowledge LfzkV2.Current.ZeroKnowledge.Frontend
open SumcheckV2
open scoped Classical

variable {c : Standalone.CertifiedProfile} {B : Type} [Field B] [Fintype B] [DecidableEq B] [Algebra (ZMod 2) B]
variable (S : Runtime c B) {Key Base C : Type}

/-- The standalone packing degree is nontrivial, so its payload is the
response pair. -/
def packingEquiv : PackingPayload B S.g.packingDegree ≃ (Fin S.binary.degree → B) × B :=
  Equiv.cast (by
    change (if S.binary.degree = 1 then Unit else (Fin S.binary.degree → B) × B) = _
    rw [if_neg S.binary.degree_gt.ne'])

theorem packingPair_eq {Auth : Type} (body : Body S.g B Auth) :
    ProtocolWrites.packingPair body = some (packingEquiv S body.packing) := by
  unfold ProtocolWrites.packingPair
  rw [dif_neg S.g.packingNontrivial.ne']
  rfl

def rawBody (commitment : Digest) (result : Frontend.CompleteSimulation.RawResult S Key Base C) :
    Body S.g B (OpeningBody.Authentication S.g) where
  commitment := commitment
  fingerprints := result.fingerprints
  binary := CompleteShape.bodyEquiv S.plan result.binaryPayload
  packing := (packingEquiv S).symm result.packing
  binaryBackend := ⟨⟨fun _ => (0:B),fun _ => (0:B)⟩,fun _ _ => (0:B)⟩
  authentication := {
    nonce := fun _ _ => 0
    frontierLength := ⟨0,Nat.succ_pos _⟩
    frontier := Fin.elim0 }

theorem packingPair_rawBody (commitment : Digest)
    (result : Frontend.CompleteSimulation.RawResult S Key Base C) :
    ProtocolWrites.packingPair (rawBody S commitment result) = some result.packing := by
  unfold ProtocolWrites.packingPair
  rw [dif_neg S.g.packingNontrivial.ne']
  simp only [rawBody,packingEquiv,eq_mp_eq_cast]
  change some (cast _ (cast _ result.packing)) = _
  rw [cast_cast]
  rfl

def body (commitment : Digest) (result : Frontend.CompleteSimulation.Result S Key Base C) :
    Body S.g B (OpeningBody.Authentication S.g) :=
  rawBody S commitment result.raw

end LfzkV2.Standalone.ZeroKnowledge.CompleteFrontendBody
