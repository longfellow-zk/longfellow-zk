import LfzkV2.Current.OpeningBody
import LfzkV2.Standalone.Opening
import LfzkV2.Standalone.ApplicationStatement
import LfzkV2.Joint.Single.Basic

/-! The physical opening layout of the standalone proof (`Current.OpeningBody`
for one field): `u, m, witness, fstar` inside the one participant's leaf. All
rows, nonce bytes and frontier nodes come from the actual proof body; only the
sampled column positions are supplied by transcript replay. The row order
(`leafEquiv`) is reused. -/
namespace LfzkV2.Standalone.OpeningBody
open LfzkV2.Current RecursivePolygero LigeroFamily RecursivePolygero.Local.Polygero
open Current.OpeningBody (leafEquiv)

/-- The parser checks queries times tree depth, and the model also caps the
count at 2^32-1. Both bounds apply before node allocation. -/
def frontierCapacity (g : Standalone.Geometry) : ℕ :=
  min (2^32-1) (g.openings*(Nat.clog 2 g.columns+1))

theorem frontierCapacity_lt (g : Standalone.Geometry) : frontierCapacity g < 2^64 :=
  lt_of_le_of_lt (min_le_left _ _) (by norm_num)

/-- One nonce vector and one frontier; the length is the actual serialized
count, and the vector has exactly that length. -/
structure Authentication (g : Standalone.Geometry) where
  nonce : Fin g.openings → MerkleNonce
  frontierLength : Fin (frontierCapacity g+1)
  frontier : Fin frontierLength.val → Digest

noncomputable instance (g : Standalone.Geometry) : Fintype (Authentication g) := by
  classical
  apply Fintype.ofInjective (fun a : Authentication g =>
    (a.nonce,(⟨a.frontierLength,a.frontier⟩ :
      (length : Fin (frontierCapacity g+1)) × (Fin length.val → Digest))))
  intro a b h
  cases a
  cases b
  cases h
  rfl

variable {g : Standalone.Geometry} {E : Type} {k s n t : ℕ}

def participantLeaf (P : Joint.Participant k s n t)
    (field : E → P.Carrier) (hrows : g.dataRows = P.backend.nw)
    (values : Fin (g.dataRows+3) → E) : P.Leaf :=
  let physical : Fin (P.backend.nw+3) → P.Carrier :=
    fun i => field (values (Fin.cast (by rw [hrows]) i))
  cast (by change MerkleCompiler.Leaf P.Carrier P.backend.nw 0 =
      MerkleCompiler.Leaf P.Carrier P.backend.nw P.backend.nq; rw [P.linearOnly])
    (leafEquiv P.Carrier P.backend.nw physical)

def raw (P : Joint.Participant k s n t) (field : E → P.Carrier)
    (hB : g.dataRows = P.backend.nw) (hopenings : g.openings = t)
    (proof : Proof g E (Authentication g)) :
    OrderedOpening.Raw t MerkleNonce (Joint.Single.family P).Leaf Digest where
  values j := fun _ => participantLeaf P field hB
    (fun i => proof.body.binaryBackend.rows i (Fin.cast hopenings.symm j))
  nonce j := proof.body.authentication.nonce (Fin.cast hopenings.symm j)
  frontier := List.ofFn proof.body.authentication.frontier

/-- The scalar and row decoder is invertible, including its physical
u, m, witness, fstar row order. -/
def participantEquiv (Q : Joint.Participant k s n t)
    (field : E ≃ Q.Carrier) (hrows : g.dataRows = Q.backend.nw) :
    (Fin (g.dataRows+3) → E) ≃ Q.Leaf :=
  ((Equiv.arrowCongr (finCongr (congrArg (fun rows => rows+3) hrows)) field).trans
    (leafEquiv Q.Carrier Q.backend.nw)).trans
      (Equiv.cast (by change MerkleCompiler.Leaf Q.Carrier Q.backend.nw 0 =
        MerkleCompiler.Leaf Q.Carrier Q.backend.nw Q.backend.nq; rw [Q.linearOnly]))

theorem participantEquiv_apply (Q : Joint.Participant k s n t)
    (field : E ≃ Q.Carrier) (hrows : g.dataRows = Q.backend.nw)
    (values : Fin (g.dataRows+3) → E) :
    participantEquiv Q field hrows values = participantLeaf Q field hrows values := rfl

end LfzkV2.Standalone.OpeningBody
