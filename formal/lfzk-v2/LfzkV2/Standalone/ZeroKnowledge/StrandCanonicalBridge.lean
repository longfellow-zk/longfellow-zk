import LfzkV2.Standalone.ZeroKnowledge.StrandCanonicalBackend

/-! Exact backend privacy at the actual canonical SHA opening reader
(`Current.ZeroKnowledge.StrandCanonicalBackend` bridge for one field). The
statement and all batching scalars are fixed by the preceding frontend. Only
the reader of the complete H/Z response is adaptive. No oracle answer,
opening set, or reader state is independently refreshed. -/
noncomputable section
namespace LfzkV2.Standalone.ZeroKnowledge.StrandCanonicalBackend
open LfzkV2.Current LfzkV2.Current.ZeroKnowledge
open RecursivePolygero Merkle Merkle.MH LigeroFamily TranscriptV2
open scoped Classical

variable {c : Standalone.CertifiedProfile} {B : Type} [Field B] [Fintype B] [DecidableEq B] [Algebra (ZMod 2) B]
variable (S : Runtime c B) {blocks : ℕ}
local notation "Body" => Standalone.Body S.g B (OpeningBody.Authentication S.g)
local notation "Point" => S.fmt.Point
local notation "Request" => S.fmt.Request
local notation "Public" => CompleteCanonicalVerifier.publicConfig S
local notation "Cells" => Current.ZeroKnowledge.Backend.Cells B (ConcreteSetup.rows c S.binary.cells)
  (ConcreteSetup.width c)
variable (metadata : S.fmt.RequestMetadata S.protocol.Answer) (hdeg : 2*c.t-1 ≤ c.k)
local notation "Masks" => Backend.ProfileTape S.openings_lt hdeg S.nodes S.binary.cells

/-- The actual witness-bearing backend, using the same canonical parser,
batching round, complete response payload and physical opening reader. -/
def respondHonest
    (roundSampler : Point → Merkle.RandomOracle.Tree Strand.Word Strand.Digest (Option S.protocol.Answer) blocks)
    (batchingSamples : S.protocol.Answer → RuntimeVerifier.RawSamples S.binary S.protocol.P Public)
    (request : Request) (frontend : Body) (SHA : Strand.Oracle) (cells : Cells) (tape : Masks) :
    Option (BackendOutput S) := do
  let H := logicalOracle S roundSampler S.protocol.cfg.fallback SHA
  let data ← CompleteCanonicalVerifier.statementAt S metadata request frontend H
  let coin := typedCoin S (CompleteCanonicalVerifier.batchingCoin S metadata batchingSamples request frontend H)
  pure (Backend.Adaptive.honest (Backend.profileGeometry S.openings_lt hdeg S.nodes)
    (typedStatement S data.2.statement) coin OrderedOpening.query
    (select S metadata roundSampler request frontend SHA) cells tape)

theorem respondHonest_congr_reads
    (roundSampler : Point → Merkle.RandomOracle.Tree Strand.Word Strand.Digest (Option S.protocol.Answer) blocks)
    (batchingSamples : S.protocol.Answer → RuntimeVerifier.RawSamples S.binary S.protocol.P Public)
    (request : Request) (frontend : Body) (SHA SHA' : Strand.Oracle) (cells : Cells) (tape : Masks)
    (agree : @StrandReadWindow.Agree Point (StrandRuntime.history S.fmt.wire S.fmt.body) SHA SHA') :
    respondHonest S metadata hdeg roundSampler batchingSamples request frontend SHA cells tape =
      respondHonest S metadata hdeg roundSampler batchingSamples request frontend SHA' cells tape := by
  simp only [respondHonest,logicalOracle_congr_reads S roundSampler S.protocol.cfg.fallback SHA SHA' agree,
    select_congr_reads S metadata roundSampler request frontend SHA SHA' agree]

theorem respondHonest_congr
    (roundSampler : Point → Merkle.RandomOracle.Tree Strand.Word Strand.Digest (Option S.protocol.Answer) blocks)
    (batchingSamples : S.protocol.Answer → RuntimeVerifier.RawSamples S.binary S.protocol.P Public)
    (request : Request) (frontend : Body) (SHA SHA' : Strand.Oracle) (cells : Cells) (tape : Masks)
    (agree : ∀ input : Strand.Input, SHA input.encode = SHA' input.encode) :
    respondHonest S metadata hdeg roundSampler batchingSamples request frontend SHA cells tape =
      respondHonest S metadata hdeg roundSampler batchingSamples request frontend SHA' cells tape := by
  simp only [respondHonest,logicalOracle_congr S roundSampler S.protocol.cfg.fallback SHA SHA' agree,
    select_congr S metadata roundSampler request frontend SHA SHA' agree]

/-- Instantiate the response-adaptive equivalence at the actual canonical
statement, batching reader, and numbered SHA opening selector. -/
def responseCoupling
    (roundSampler : Point → Merkle.RandomOracle.Tree Strand.Word Strand.Digest (Option S.protocol.Answer) blocks)
    (batchingSamples : S.protocol.Answer → RuntimeVerifier.RawSamples S.binary S.protocol.P Public)
    (request : Request) (frontend : Body) (SHA : Strand.Oracle) (cells : Cells)
    (satisfied : ∀ data,
      CompleteCanonicalVerifier.statementAt S metadata request frontend
        (logicalOracle S roundSampler S.protocol.cfg.fallback SHA) = some data →
      data.2.statement.Satisfies (Current.ZeroKnowledge.Backend.logical cells)) : Masks ≃ Masks :=
  let H := logicalOracle S roundSampler S.protocol.cfg.fallback SHA
  match parsed : CompleteCanonicalVerifier.statementAt S metadata request frontend H with
  | none => Equiv.refl _
  | some data =>
    let coin := typedCoin S (CompleteCanonicalVerifier.batchingCoin S metadata batchingSamples request frontend H)
    Backend.Adaptive.adaptiveCoupling (Backend.profileGeometry S.openings_lt hdeg S.nodes)
      (Backend.reference S.openings_lt) (pivot S) (typedStatement S data.2.statement) coin OrderedOpening.query
      (select S metadata roundSampler request frontend SHA)
      cells (typedStatement_holds S data.2.statement cells (satisfied data parsed))

theorem backend_view
    (roundSampler : Point → Merkle.RandomOracle.Tree Strand.Word Strand.Digest (Option S.protocol.Answer) blocks)
    (batchingSamples : S.protocol.Answer → RuntimeVerifier.RawSamples S.binary S.protocol.P Public)
    (request : Request) (frontend : Body) (SHA : Strand.Oracle) (cells : Cells)
    (satisfied : ∀ data,
      CompleteCanonicalVerifier.statementAt S metadata request frontend
        (logicalOracle S roundSampler S.protocol.cfg.fallback SHA) = some data →
      data.2.statement.Satisfies (Current.ZeroKnowledge.Backend.logical cells)) (tape : Masks) :
    respond S metadata hdeg roundSampler batchingSamples request frontend SHA
        (responseCoupling S metadata hdeg roundSampler batchingSamples request frontend SHA cells satisfied tape) =
      respondHonest S metadata hdeg roundSampler batchingSamples request frontend SHA cells tape := by
  let H := logicalOracle S roundSampler S.protocol.cfg.fallback SHA
  cases parsed : CompleteCanonicalVerifier.statementAt S metadata request frontend H with
  | none =>
      dsimp only [H] at parsed
      simp only [respond,respondHonest,responseCoupling,parsed,Option.bind_eq_bind,Option.bind_none]
  | some data =>
      dsimp only [H] at parsed
      let coin := typedCoin S (CompleteCanonicalVerifier.batchingCoin S metadata batchingSamples request frontend H)
      let choose := select S metadata roundSampler request frontend SHA
      have couplingEq :
          responseCoupling S metadata hdeg roundSampler batchingSamples request frontend SHA cells satisfied =
          Backend.Adaptive.adaptiveCoupling (Backend.profileGeometry S.openings_lt hdeg S.nodes)
            (Backend.reference S.openings_lt) (pivot S) (typedStatement S data.2.statement) coin
            OrderedOpening.query choose cells
            (typedStatement_holds S data.2.statement cells (satisfied data parsed)) := by
        unfold responseCoupling
        dsimp only
        split
        · rename_i missing
          have impossible := missing.symm.trans parsed
          cases impossible
        · rename_i result selected
          have same : result = data := Option.some.inj (selected.symm.trans parsed)
          subst result
          rfl
      rw [couplingEq]
      simp only [respond,respondHonest,parsed,Option.bind_eq_bind,Option.bind_some]
      apply congrArg some
      exact Backend.Adaptive.adaptiveCoupling_view
        (r := c.t) (w := ConcreteSetup.width c) (n := c.n) (s := c.s)
        (nw := ConcreteSetup.rows c S.binary.cells) (E := Fin S.protocol.cfg.countBinary)
        (Backend.profileGeometry S.openings_lt hdeg S.nodes)
        (Backend.reference S.openings_lt) (pivot S) (typedStatement S data.2.statement) coin
        OrderedOpening.query choose cells
        (typedStatement_holds S data.2.statement cells (satisfied data parsed)) tape

end LfzkV2.Standalone.ZeroKnowledge.StrandCanonicalBackend
