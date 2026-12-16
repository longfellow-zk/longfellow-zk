import LfzkV2.Standalone.OpeningBody
import Merkle.Hiding

/-! Encode a complete body from the public backend view alone
(`Current.ZeroKnowledge.CompletePublicBody` for one field): its response
array, ordered opened tuple columns, opened nonces and frontier. No unopened
column, private mask or Merkle oracle is an input. This is the observer-side
encoder used in the backend privacy hybrid. -/
noncomputable section
namespace LfzkV2.Standalone.ZeroKnowledge.CompletePublicBody
open LfzkV2.Current
open Merkle Merkle.MH RecursivePolygero LigeroFamily
open scoped Classical

variable {g : Standalone.Geometry} {F' : Type} {k s n t : ℕ}

def fillRows (body : Body g F' (OpeningBody.Authentication g)) (response : Response g F')
    (rows : Fin (g.dataRows+3) → Fin g.openings → F')
    (nonce : Fin g.openings → MerkleNonce) (frontier : List Digest)
    (capacity : frontier.length ≤ OpeningBody.frontierCapacity g) :
    Body g F' (OpeningBody.Authentication g) :=
  { body with
    binaryBackend := ⟨response,rows⟩
    authentication := {
      nonce := nonce
      frontierLength := ⟨frontier.length,Nat.lt_succ_of_le capacity⟩
      frontier := fun i => frontier[i.val]'i.isLt } }

variable (P : Joint.Participant k s n t)
variable (field : F' ≃ P.Carrier)
variable (hB : g.dataRows = P.backend.nw) (hopenings : g.openings = t)

def fill (body : Body g F' (OpeningBody.Authentication g)) (response : Response g F')
    (raw : OrderedOpening.Raw t MerkleNonce (Joint.Single.family P).Leaf Digest)
    (capacity : raw.frontier.length ≤ OpeningBody.frontierCapacity g) :
    Body g F' (OpeningBody.Authentication g) :=
  fillRows body response
    (fun row query => (OpeningBody.participantEquiv P field hB).symm
      (Joint.Single.leafEquiv P (raw.values (Fin.cast hopenings query))) row)
    (fun query => raw.nonce (Fin.cast hopenings query)) raw.frontier capacity

def ordered {Column : Type} (indices : Fin t ↪ Fin n)
    (columns : ↥(OrderedOpening.query indices).coordinates → Column)
    (opening : Opening n (OrderedOpening.query indices).coordinates MerkleNonce Digest) :
    OrderedOpening.Raw t MerkleNonce Column Digest where
  values i := columns (OrderedOpening.order indices i)
  nonce i := opening.nonce (OrderedOpening.order indices i)
  frontier := List.ofFn fun i : Fin (Heap.frontierList n (OrderedOpening.query indices).coordinates).length =>
    opening.frontierValue ⟨(Heap.frontierList n (OrderedOpening.query indices).coordinates)[i.val]'i.isLt,
      Heap.mem_frontierList.mp (List.getElem_mem i.isLt)⟩

theorem ordered_frontier_bound {Column : Type} (indices : Fin t ↪ Fin n)
    (columns : ↥(OrderedOpening.query indices).coordinates → Column)
    (opening : Opening n (OrderedOpening.query indices).coordinates MerkleNonce Digest) :
    (ordered indices columns opening).frontier.length ≤ t*(Heap.heapDepth n+1) := by
  have bound := Heap.frontier_card_le n (OrderedOpening.query indices).coordinates
  simpa only [ordered,List.length_ofFn,Heap.frontierList_length,QuerySet.card_coordinates] using bound

end LfzkV2.Standalone.ZeroKnowledge.CompletePublicBody
