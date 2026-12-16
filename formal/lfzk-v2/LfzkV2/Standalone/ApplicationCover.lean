import LfzkV2.Standalone.ApplicationStatement

/-! End-to-end algebraic extraction cover of the standalone protocol
(`Current.ApplicationCover` for one field). The authenticated statement is the
exact compiled row list followed by the two dedicated fingerprint rows. -/
noncomputable section
namespace LfzkV2.Standalone.Application
open RecursivePolygero NonrecursiveFS Counting SumcheckV2 WitnessSelection LfzkV2.Current
open LfzkV2.Current.Application (FieldBackend FieldBackend.participant)

variable {B I J SlotB PadB IB CB : Type}
variable [Field B] [Fintype B] [DecidableEq B] [Algebra (ZMod 2) B]
  [Fintype I] [DecidableEq I] [Fintype J] [Fintype IB] [DecidableEq IB]
variable {k s n t : ℕ}

/-- The prefix fixes its affine statement data. Late authentication adds
only the recovered oracle and backend exchange. -/
structure Authentication (A : System B I J SlotB PadB IB CB) (P : FieldBackend B k s n t)
    extends prefixData : StatementData A P where
  oracle : JointResponse.Oracle P.participant
  coin : JointResponse.Coin P.participant
  response : JointResponse.Response P.participant
  cutoff : ℕ

/-- Transcript-assisted extraction, as in Polygero (`scanRecoverAt`): the
backend coin and response identify the good columns of the committed rows,
each row is uniquely decoded on them, and the recovered tableau is projected
to its selected cells. It forms no candidate list. -/
def StatementData.recover {A : System B I J SlotB PadB IB CB} {P : FieldBackend B k s n t}
    (d : StatementData A P) (oracle : JointResponse.Oracle P.participant)
    (coin : JointResponse.Coin P.participant) (response : JointResponse.Response P.participant) :
    Option (Candidate B IB) :=
  (scanRecoverAt P.backend d.statement oracle coin response).map fun gB =>
    FingerprintRows.view P.backend d.primaryB
      (fun i => A.binaryLayout (.inl i)) (fun j => A.binaryLayout (.inr j)) gB

namespace Authentication
variable {A : System B I J SlotB PadB IB CB} {P : FieldBackend B k s n t}
variable (a : Authentication A P)

def statement : JointResponse.Statement P.participant := a.prefixData.statement

def context : Selection.Context B IB where
  list := (committedCandidates P.backend a.oracle a.cutoff).image
    (FingerprintRows.view P.backend a.primaryB
      (fun i => A.binaryLayout (.inl i)) (fun j => A.binaryLayout (.inr j)))
  coins := a.coinsB
  response := a.targetB

def BackendBad : Prop :=
  JointResponse.failure P.participant a.statement a.oracle a.coin a.response ∨
    decodedOutsideList P.backend a.statement a.oracle a.coin a.response a.cutoff ∨
    a.context.Collision

/-- Transcript-assisted extraction at the authenticated data. -/
def recover : Option (Candidate B IB) := a.prefixData.recover a.oracle a.coin a.response

/-- Recovery fails exactly on the backend's own failure event. -/
theorem recover_isSome (hrecovered : ¬ JointResponse.failure P.participant
    a.statement a.oracle a.coin a.response) : a.recover.isSome := by
  obtain ⟨gB,hB⟩ : ∃ gB, scanRecoverAt P.backend a.prefixData.statement a.oracle a.coin a.response = some gB :=
    Option.ne_none_iff_exists'.mp hrecovered
  simp only [recover,StatementData.recover,hB]
  rfl

/-- Every recovered candidate satisfies the frontend rows. The proof reads
only the uniquely decoded tableau and the appended affine statement. -/
theorem recover_rows (w : Candidate B IB) (hw : a.recover = some w) :
    RowsHold A.binary.rows (A.binaryRead w) := by
  simp only [recover,StatementData.recover,Option.map_eq_some_iff] at hw
  obtain ⟨gB,hB,rfl⟩ := hw
  have hb := FingerprintRows.decoded_view P.backend A.binary.rows a.primaryB _ _ a.coinsB a.targetB
    a.equationsB a.oracle a.coin a.response gB hB
  exact (FingerprintRows.rows_realized A.binaryLayout A.binary.rows _).mpr hb.1

/-- Outside the backend events, the recovered candidate is the one that early
fingerprint selection picks from the commitment-only list. -/
theorem recover_eq_extract (hgood : ¬ a.BackendBad) : a.recover = a.context.extract := by
  obtain ⟨gB,hB,hs,_⟩ := BackendSelection.recovered_selected P.participant
    A.binary.rows a.primaryB (fun i => A.binaryLayout (.inl i)) (fun j => A.binaryLayout (.inr j))
    a.coinsB a.targetB a.equationsB a.oracle a.coin a.response a.cutoff
    (fun h => hgood (Or.inl h)) (fun h => hgood (Or.inr (Or.inl h)))
    (fun h => hgood (Or.inr (Or.inr h)))
  have hB' : scanRecoverAt P.backend a.prefixData.statement a.oracle a.coin a.response = some gB := hB
  rw [show a.context.extract = _ from hs]
  simp only [recover,StatementData.recover,hB']
  rfl

/-- The recovered candidate is a satisfying application witness, or the
backend events hold, or the frontend's algebraic event holds for the
early-selected candidate. -/
theorem extraction_reduction :
    (∃ w, a.recover = some w ∧ A.True w) ∨ a.BackendBad ∨
      (∃ w, a.context.extract = some w ∧ A.Bad w) := by
  by_cases hbad : a.BackendBad
  · exact Or.inr (Or.inl hbad)
  obtain ⟨w,hw⟩ := Option.isSome_iff_exists.mp (a.recover_isSome fun h => hbad (Or.inl h))
  rcases A.rows_reduction w (a.recover_rows w hw) with htrue | hfront
  · exact Or.inl ⟨w,hw,htrue⟩
  · exact Or.inr (Or.inr ⟨w,(a.recover_eq_extract hbad) ▸ hw,hfront⟩)

/-- Specialization to failure of transcript-assisted extraction, retaining
the early-selected candidate for the later query-local causal cover. -/
theorem extraction_failure_cover
    (hfailure : ¬ ∃ w, a.recover = some w ∧ A.True w) :
    a.BackendBad ∨ (∃ w, a.context.extract = some w ∧ A.Bad w) :=
  a.extraction_reduction.resolve_left hfailure

end Authentication
end LfzkV2.Standalone.Application
