import LfzkV2.Standalone.ZeroKnowledge.StrandCanonicalBridge

/-! The response-adaptive honest backend opens the same physical columns that
were committed before any batching or opening challenge
(`Current.ZeroKnowledge.StrandCanonicalBackend` columns for one field). The
column map depends only on logical cells and the original backend mask tape. -/
noncomputable section
namespace LfzkV2.Standalone.ZeroKnowledge.StrandCanonicalBackend
open LfzkV2.Current LfzkV2.Current.ZeroKnowledge
open RecursivePolygero LigeroFamily RecursivePolygero.Local
open scoped Classical

variable {c : Standalone.CertifiedProfile} {B : Type} [Field B] [Fintype B] [DecidableEq B] [Algebra (ZMod 2) B]
variable (S : Runtime c B) (hdeg : 2*c.t-1 ≤ c.k)
local notation "Cells" => Current.ZeroKnowledge.Backend.Cells B (ConcreteSetup.rows c S.binary.cells)
  (ConcreteSetup.width c)
local notation "Masks" => Backend.ProfileTape S.openings_lt hdeg S.nodes S.binary.cells

def committedColumns (cells : Cells) (tape : Masks) : Fin c.n → PhysicalColumn S :=
  fun index => (Current.OpeningBody.leafEquiv B (ConcreteSetup.rows c S.binary.cells)).symm
    (MerkleCompiler.columnsEquiv B (ConcreteSetup.rows c S.binary.cells) 0 c.n
      (PolygeroZk.oracle (Backend.profileGeometry S.openings_lt hdeg S.nodes)
        (Current.ZeroKnowledge.Backend.messages cells) tape) index)

variable {E : Type} [Fintype E]
variable (statement : ConstraintSystem B (ConcreteSetup.rows c S.binary.cells) 0 (ConcreteSetup.width c) E)
variable (coin : Polygero.Coin B E (ConcreteSetup.rows c S.binary.cells) 0 c.s)

theorem openedColumns_real (indices : Fin c.t ↪ Fin c.n) (cells : Cells) (tape : Masks) :
    let proved := Current.ZeroKnowledge.Backend.real (Backend.profileGeometry S.openings_lt hdeg S.nodes)
      (OrderedOpening.query indices) cells statement coin tape
    openedColumns S indices proved.1 = fun index => committedColumns S hdeg cells tape index.val := by
  rfl

/-- The response-dependent selector changes which columns are disclosed.
Every disclosed value is still read from the original committed oracle. -/
theorem openedColumns_adaptiveHonest
    (select : Responses (c := c) (B := B) → Option (Fin c.t ↪ Fin c.n)) (cells : Cells) (tape : Masks)
    (indices : Fin c.t ↪ Fin c.n)
    (opened : Backend.Adaptive.Opened (F := B) (nw := ConcreteSetup.rows c S.binary.cells)
      (OrderedOpening.query indices))
    (selected : (Backend.Adaptive.honest (Backend.profileGeometry S.openings_lt hdeg S.nodes)
      statement coin OrderedOpening.query select cells tape).2 = some ⟨indices,opened⟩) :
    openedColumns S indices opened = fun index => committedColumns S hdeg cells tape index.val := by
  unfold Backend.Adaptive.honest at selected
  cases found : select (Backend.Adaptive.honestResponse
      (Backend.profileGeometry S.openings_lt hdeg S.nodes) statement coin cells tape) with
  | none => simp only [found,Option.map_none,reduceCtorEq] at selected
  | some actual =>
      simp only [found,Option.map_some,Option.some.injEq] at selected
      cases selected
      exact openedColumns_real S hdeg statement coin indices cells tape

variable {blocks : ℕ}

/-- Parsing the actual statement and batching challenges changes no committed
column. This is the concrete bridge to the indexed commitment-hiding game. -/
theorem respondHonest_columns (metadata : S.fmt.RequestMetadata S.protocol.Answer)
    (roundSampler : S.fmt.Point →
      Merkle.RandomOracle.Tree TranscriptV2.Strand.Word TranscriptV2.Strand.Digest (Option S.protocol.Answer) blocks)
    (batchingSamples : S.protocol.Answer → RuntimeVerifier.RawSamples S.binary S.protocol.P
      (CompleteCanonicalVerifier.publicConfig S))
    (request : S.fmt.Request) (frontend : Standalone.Body S.g B (OpeningBody.Authentication S.g))
    (SHA : TranscriptV2.Strand.Oracle) (cells : Cells) (tape : Masks)
    (responses : Responses (c := c) (B := B)) (indices : Fin c.t ↪ Fin c.n)
    (opened : Backend.Adaptive.Opened (F := B) (nw := ConcreteSetup.rows c S.binary.cells)
      (OrderedOpening.query indices))
    (selected : respondHonest S metadata hdeg roundSampler batchingSamples request frontend SHA cells tape =
      some (responses,some ⟨indices,opened⟩)) :
    openedColumns S indices opened = fun index => committedColumns S hdeg cells tape index.val := by
  simp only [respondHonest,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at selected
  obtain ⟨data,parsed,returned⟩ := selected
  exact openedColumns_adaptiveHonest S hdeg _ _ _ cells tape indices opened (congrArg Prod.snd returned)

end LfzkV2.Standalone.ZeroKnowledge.StrandCanonicalBackend
