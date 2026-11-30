import LfzkV2.Current.BackendBody
import LfzkV2.Standalone.ApplicationStatement
import LfzkV2.Standalone.BackendPositions
import LfzkV2.Standalone.Replay

/-! Pure v2 backend body decoding and opening-boundary framing. H/Z are
evaluations at the first oracle nodes, decoded by interpolation. The finite
coefficient representation belongs to the algebraic backend only. This module
contains no execution, charging or accepted-failure assumptions. -/
noncomputable section
namespace LfzkV2.Standalone
open LfzkV2.Current

namespace Replay.Encoding
variable {g : Standalone.Geometry} {F' : Type} {Auth Key Block C Response : Type}

/-- The opening boundary writes the complete response pair. Earlier block
encoders are preserved; this is an immutable definition of the complete
encoder, not a change to transcript state during verification. -/
def withOpening (earlier : Encoding g F' Auth Key Block C)
    (responses : Output g F' Auth → Response) (encode : Response → Block) :
    Encoding g F' Auth Key Block C where
  context := earlier.context
  block proof i past := if i = g.openingIndex then encode (responses proof) else earlier.block proof i past

@[simp] theorem withOpening_context (earlier : Encoding g F' Auth Key Block C)
    (responses : Output g F' Auth → Response) (encode : Response → Block)
    (proof : Output g F' Auth) :
    (earlier.withOpening responses encode).context proof = earlier.context proof := rfl

@[simp] theorem withOpening_block (earlier : Encoding g F' Auth Key Block C)
    (responses : Output g F' Auth → Response) (encode : Response → Block)
    (proof : Output g F' Auth) (past : Fin g.openingIndex.val → C) :
    (earlier.withOpening responses encode).block proof g.openingIndex past = encode (responses proof) := by
  simp only [withOpening, ↓reduceIte]

theorem withOpening_block_earlier (earlier : Encoding g F' Auth Key Block C)
    (responses : Output g F' Auth → Response) (encode : Response → Block)
    (proof : Output g F' Auth) (i : Fin g.roles.length) (past : Fin i.val → C)
    (hi : i ≠ g.openingIndex) :
    (earlier.withOpening responses encode).block proof i past = earlier.block proof i past := by
  simp only [withOpening, if_neg hi]

end Replay.Encoding

namespace Response
variable {g : Standalone.Geometry} {F G : Type}

/-- Coefficient decoding preserves every field cell and has a genuine
inverse. The wire representation need not itself carry field operations. -/
def mapEquiv (field : F ≃ G) : Response g F ≃ Response g G where
  toFun response := ⟨field ∘ response.h,field ∘ response.z⟩
  invFun response := ⟨field.symm ∘ response.h,field.symm ∘ response.z⟩
  left_inv response := by
    cases response
    simp only [Function.comp_def, Equiv.symm_apply_apply]
  right_inv response := by
    cases response
    simp only [Function.comp_def, Equiv.apply_symm_apply]

/-- The transmitted H/Z arrays are samples on the oracle prefix. Decode
them by evaluation-domain interpolation, as `interpolate_range(k, ...)` does
in the runtime verifier. -/
def polynomialEquiv (g : Standalone.Geometry) (F : Type) [Field F] [DecidableEq F]
    (hNodes : Fin (g.rowDimension+g.maskingDegree) → F) (hInjective : Function.Injective hNodes)
    (zNodes : Fin (2*g.rowDimension) → F) (zInjective : Function.Injective zNodes) :
    Response g F ≃ RecursivePolygero.Local.LigeroPayload F g.rowDimension g.maskingDegree where
  toFun response := {
    primary := (Current.Response.evaluationEquiv F hNodes hInjective).symm response.h
    arithmetic := (Current.Response.evaluationEquiv F zNodes zInjective).symm response.z }
  invFun response := {
    h := Current.Response.evaluationEquiv F hNodes hInjective response.primary
    z := Current.Response.evaluationEquiv F zNodes zInjective response.arithmetic }
  left_inv response := by cases response; simp only [Equiv.apply_symm_apply]
  right_inv response := by cases response; simp only [Equiv.symm_apply_apply]

end Response

namespace BackendVerifier
open LfzkV2.Current.Application RecursivePolygero

variable {g : Standalone.Geometry} {F' : Type} {Auth Key Block C : Type}
variable {B : Type}
variable [Field B] [Fintype B] [DecidableEq B] [Algebra (ZMod 2) B] [Fintype C]
variable {k s n t : ℕ}
variable (P : FieldBackend B k s n t)

section Coefficients
variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

/-- Public shared geometry reindexes coefficient lengths, without changing
any decoded field value. -/
def payloadEquiv (participant : FieldBackend F k s n t)
    (hrow : g.rowDimension = k) (hmask : g.maskingDegree = s) (hproduct : 2*k ≤ n) :
    Response g F ≃ participant.participant.Response :=
  let hlength : g.rowDimension+g.maskingDegree ≤ participant.backend.n := by
    simpa only [hrow,hmask,participant.dimension,participant.batching] using participant.backend.primary_le
  let zlength : 2*g.rowDimension ≤ participant.backend.n := by
    simpa only [hrow,participant.columns] using hproduct
  let nodes := fun (d : ℕ) (hd : d ≤ participant.backend.n) (i : Fin d) =>
    participant.backend.domain.point (LigeroFamily.codePosition ⟨i.val,lt_of_lt_of_le i.isLt hd⟩)
  let injective := fun (d : ℕ) (hd : d ≤ participant.backend.n) =>
    show Function.Injective (nodes d hd) from by
      intro i j h
      have he := participant.backend.domain.injective h
      exact Fin.ext (congrArg (fun z : LigeroFamily.Position participant.backend.r participant.backend.w
        participant.backend.n => match z with | .inl _ => 0 | .inr i => i.val) he)
  (Response.polynomialEquiv g F (nodes _ hlength) (injective _ hlength)
    (nodes _ zlength) (injective _ zlength)).trans (Equiv.cast (by
    change RecursivePolygero.Local.LigeroPayload F g.rowDimension g.maskingDegree =
      RecursivePolygero.Local.LigeroPayload F (participant.backend.r+participant.backend.w)
        participant.backend.s
    rw [hrow,hmask,participant.dimension,participant.batching]))

end Coefficients

/-- The full payload is decoded from the proof body. The equivalence also
gives the canonical inverse used at the opening boundary. -/
def responsesEquiv (field : F' ≃ B)
    (hrow : g.rowDimension = k) (hmask : g.maskingDegree = s) (hproduct : 2*k ≤ n) :
    Response g F' ≃ JointResponse.Response P.participant :=
  (Response.mapEquiv field).trans (payloadEquiv P hrow hmask hproduct)

def responses (field : F' ≃ B)
    (hrow : g.rowDimension = k) (hmask : g.maskingDegree = s) (hproduct : 2*k ≤ n)
    (proof : Replay.Output g F' Auth) : JointResponse.Response P.participant :=
  responsesEquiv P field hrow hmask hproduct proof.body.binaryBackend.response

def encodeResponses (field : F' ≃ B)
    (hrow : g.rowDimension = k) (hmask : g.maskingDegree = s) (hproduct : 2*k ≤ n)
    (wire : Response g F' → Block) (response : JointResponse.Response P.participant) : Block :=
  wire ((responsesEquiv P field hrow hmask hproduct).symm response)

omit [Algebra (ZMod 2) B] in
theorem encodeResponses_injective (field : F' ≃ B)
    (hrow : g.rowDimension = k) (hmask : g.maskingDegree = s) (hproduct : 2*k ≤ n)
    (wire : Response g F' → Block) (hwire : Function.Injective wire) :
    Function.Injective (encodeResponses P field hrow hmask hproduct wire) :=
  hwire.comp (responsesEquiv P field hrow hmask hproduct).symm.injective

omit [Algebra (ZMod 2) B] in
theorem encodeResponses_body (field : F' ≃ B)
    (hrow : g.rowDimension = k) (hmask : g.maskingDegree = s) (hproduct : 2*k ≤ n)
    (wire : Response g F' → Block) (proof : Replay.Output g F' Auth) :
    encodeResponses P field hrow hmask hproduct wire (responses P field hrow hmask hproduct proof) =
      wire proof.body.binaryBackend.response :=
  congrArg wire ((responsesEquiv P field hrow hmask hproduct).symm_apply_apply _)

end BackendVerifier
end LfzkV2.Standalone
