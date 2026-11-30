import LfzkV2.Current.Finite
import LfzkV2.Standalone.Messages

/-! Finiteness of the standalone message types (`Current.Finite` for one
field). The `Input`, layer-payload and packing-payload instances are reused. -/
noncomputable section
namespace LfzkV2.Standalone
open LfzkV2.Current

instance batchSamplesFintype (g : Geometry) (F : Type) [Fintype F] :
    Fintype (BatchSamples g F) := by
  apply Fintype.ofInjective (fun samples => (samples.affine,samples.polynomials))
  intro first second h
  cases first
  cases second
  cases h
  rfl

instance responseFintype (g : Geometry) (F : Type) [Fintype F] : Fintype (Response g F) := by
  apply Fintype.ofInjective (fun response => (response.h,response.z))
  intro first second h
  cases first
  cases second
  cases h
  rfl

instance fieldBodyFintype (g : Geometry) (F : Type) [Fintype F] : Fintype (FieldBody g F) := by
  apply Fintype.ofInjective (fun body => (body.response,body.rows))
  intro first second h
  cases first
  cases second
  cases h
  rfl

instance bodyFintype (g : Geometry) (F Authentication : Type) [Fintype F] [Fintype Authentication] :
    Fintype (Body g F Authentication) := by
  apply Fintype.ofInjective (fun body =>
    (body.commitment,body.fingerprints,body.binary,body.packing,body.binaryBackend,body.authentication))
  intro first second h
  cases first
  cases second
  cases h
  rfl

instance proofFintype (g : Geometry) (F Authentication : Type) [Fintype F] [Fintype Authentication] :
    Fintype (Proof g F Authentication) := by
  apply Fintype.ofInjective (fun proof => (proof.body,proof.finalSeal))
  intro first second h
  cases first
  cases second
  cases h
  rfl

instance samplesFintype (g : Geometry) (F : Type) [Zero F] [Fintype F] (role : Role) :
    Fintype (Samples g F role) := by
  classical
  rcases role with _ | ⟨side, _⟩ | ⟨side, _⟩ | ⟨side, _⟩ | ⟨side, _⟩ | ⟨side, _, _, _, last⟩ | _ | _ | _ | _ | _ <;>
    (try cases side) <;> (try cases last) <;> dsimp only [Samples] <;> infer_instance

instance roundPayloadFintype (g : Geometry) (F : Type) [Fintype F] (role : Role) :
    Fintype (RoundPayload g F role) := by
  rcases role with _ | ⟨side, _⟩ | ⟨side, _⟩ | ⟨side, _⟩ | ⟨side, _⟩ | ⟨side, _⟩ | _ | _ | _ | _ | _ <;>
    (try cases side) <;> dsimp only [RoundPayload] <;> infer_instance

end LfzkV2.Standalone
