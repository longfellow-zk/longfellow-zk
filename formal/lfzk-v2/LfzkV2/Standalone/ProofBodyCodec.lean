import LfzkV2.Current.ProofBodyCodec
import LfzkV2.Standalone.BodyScalars
import LfzkV2.Standalone.OpeningBody

/-! The component codecs of the standalone proof body
(`Current.ProofBodyCodec` for one field). The layer, frontend, packing,
digest and nonce codecs are reused; only the Polygero response depends on
the standalone geometry. The format marker is `LFV9`. -/
namespace LfzkV2.Standalone.ProofBodyCodec
open LfzkV2.Current

variable {F : Type}

private def responseData (g : Standalone.Geometry) :
    ((Fin (g.rowDimension+g.maskingDegree) → F) × (Fin (2*g.rowDimension) → F)) ≃ Response g F where
  toFun value := ⟨value.1,value.2⟩
  invFun value := (value.h,value.z)
  left_inv _ := rfl
  right_inv value := by cases value; rfl

/-- Complete H precedes complete Z. These are wire evaluation vectors, not
padded tables. -/
def response (field : PrefixCodec F) (g : Standalone.Geometry) : PrefixCodec (Response g F) :=
  ((PrefixCodec.vector field (g.rowDimension+g.maskingDegree)).pair
    (PrefixCodec.vector field (2*g.rowDimension))).equiv (responseData g)

/-- The standalone proof's marker bytes (`LFV9`), distinct from the mdoc
envelope's `MDA7` and from numbered-strand domain tags. -/
def lfv9 : Current.Bytes := [76,70,86,57]

end LfzkV2.Standalone.ProofBodyCodec
