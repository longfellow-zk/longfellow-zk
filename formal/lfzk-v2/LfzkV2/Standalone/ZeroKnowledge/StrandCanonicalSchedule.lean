import LfzkV2.Standalone.CanonicalRequest
import LfzkV2.Current.OracleWindow
import LfzkV2.Standalone.ZeroKnowledge.StrandCanonicalView
import LfzkV2.Standalone.ZeroKnowledge.StrandCanonicalColumns

/-! Identify the canonical encoder with the indexed commitment-hiding
schedule (`Current.ZeroKnowledge.StrandCanonicalBackend` schedule for one
field). Completion receives only disclosed columns. Programming those leaves
changes neither a numbered transcript query nor the final seal. -/
noncomputable section
namespace LfzkV2.Standalone.ZeroKnowledge.StrandCanonicalBackend
open LfzkV2.Current LfzkV2.Current.ZeroKnowledge
open RecursivePolygero Merkle Merkle.MH LigeroFamily TranscriptV2
open scoped Classical

variable {c : Standalone.CertifiedProfile} {B : Type} [Field B] [Fintype B] [DecidableEq B] [Algebra (ZMod 2) B]
variable (S : Runtime c B)
local notation "Public" => CompleteCanonicalVerifier.publicConfig S
local notation "First" => RuntimeVerifier.first S.binary S.protocol.P Public
local notation "Column" => StrandCanonicalBackend.Leaf S
local notation "Physical" => PhysicalColumn S
local notation "Body" => Standalone.Body S.g B (OpeningBody.Authentication S.g)
local notation "Request" => S.fmt.Request

abbrev indexedCodec : Merkle.Indexed.Codec (Fin c.n × MerkleNonce) Column Digest Bytes := codec S
abbrev indexedDecoders : Merkle.Indexed.RoleDecoders (indexedCodec S) := decoders S

local notation "Codec" => indexedCodec S
local notation "Dec" => indexedDecoders S
local notation "ToLeaf" => leafEquiv S

def nonleafOracle (read : StrandGhostMerkle.Observer.Other Codec Dec → Digest) : Strand.Oracle :=
  StrandGhostMerkle.Domains.extendOther (First).participant S.fmt.scalars S.protocol.cfg.binaryField
    S.fmt.jointContext S.columnsFit read

theorem nonleafOracle_agree (SHA : Strand.Oracle) (input : Strand.Input) :
    nonleafOracle S (fun raw => SHA raw.val) input.encode = SHA input.encode :=
  StrandGhostMerkle.Domains.extendOther_agree _ _ _ _ _ SHA input

variable {blocks : ℕ} {Observed Context : Type} {postQueries : ℕ}
variable (metadata : S.fmt.RequestMetadata S.protocol.Answer)
variable (frontierFits : c.t*(Nat.clog 2 c.n+1) ≤ 2^32-1)
variable (roundSampler : S.fmt.Point →
  RandomOracle.Tree Strand.Word Strand.Digest (Option S.protocol.Answer) blocks)
local notation "Prepare" => prepare S metadata frontierFits roundSampler

/-- This projection is defined only on the selected set. No unopened column
is required by canonical completion or its public simulator. -/
def disclosed (request : Request) (frontend : Body) (backend : Option (BackendOutput S))
    (SHA : Strand.Oracle)
    (after : Option (CanonicalRuntime.FormatOutput S.binary S.fmt) →
      RandomOracle.Tree Bytes Digest Observed postQueries) :
    (Prepare request frontend backend SHA after).opened → Column := by
  cases backend with
  | none => exact fun index => False.elim (Finset.notMem_empty index.val index.property)
  | some result =>
      rcases result with ⟨responses,selection⟩
      cases selection with
      | none => exact fun index => False.elim (Finset.notMem_empty index.val index.property)
      | some selected =>
          rcases selected with ⟨indices,opened⟩
          exact fun index => ToLeaf (openedColumns S indices opened index)

local notation "Disclosed" => disclosed S metadata frontierFits roundSampler

theorem finish_installOpened (request : Request) (frontend : Body) (responses : Responses (c := c) (B := B))
    (indices : Fin c.t ↪ Fin c.n)
    (physical : (OrderedOpening.query indices).coordinates → Physical)
    (opening : Merkle.Indexed.Opening c.n (OrderedOpening.query indices).coordinates
      (Fin c.n × MerkleNonce) Digest)
    (SHA : Strand.Oracle) (I : Finset (Fin c.n)) (nonces : I → MerkleNonce)
    (columns : I → Column) (leaves : Fin c.n → Digest) :
    finish S metadata frontierFits roundSampler request frontend responses indices physical opening
        (StrandGhostMerkle.Tree.installOpened Codec Dec SHA I nonces columns leaves) =
      finish S metadata frontierFits roundSampler request frontend responses indices physical opening SHA := by
  apply finish_oracle_congr
  intro input
  exact StrandGhostMerkle.Observer.installOpened_other Codec Dec SHA I nonces columns leaves
    (StrandGhostMerkle.Domains.inputOther (First).participant S.fmt.scalars S.protocol.cfg.binaryField
      S.fmt.jointContext S.columnsFit input)

/-- The generic opened-only completion is the existing canonical completed
view, including its conflict branch, final seal, and later raw trace. -/
theorem complete_prepared (request : Request) (frontend : Body) (backend : Option (BackendOutput S))
    (SHA : Strand.Oracle) (context : Context) (prior : List (Bytes × Digest))
    (after : Option (CanonicalRuntime.FormatOutput S.binary S.fmt) →
      RandomOracle.Tree Bytes Digest Observed postQueries)
    (leaves : Fin c.n → Digest) (nonces : Fin c.n → MerkleNonce) :
    ((context,prior),StrandGhostMerkle.Schedule.complete Codec Dec
      (Prepare request frontend backend SHA after) prior (Disclosed request frontend backend SHA after)
      ((after none).map fun observed => (none,observed)) SHA leaves (fun index => nonces index.val)) =
    fullView S metadata frontierFits roundSampler request context prior after leaves nonces frontend backend SHA := by
  cases backend with
  | none =>
      simp only [StrandGhostMerkle.Schedule.complete,prepare,disclosed,fullView,complete,
        StrandGhostMerkle.Observer.observe,StrandGhostMerkle.Tree.installOpened_empty,RandomOracle.Tree.run_map]
      simp
  | some result =>
      rcases result with ⟨responses,selection⟩
      cases selection with
      | none =>
          simp only [StrandGhostMerkle.Schedule.complete,prepare,disclosed,fullView,complete,
            StrandGhostMerkle.Observer.observe,StrandGhostMerkle.Tree.installOpened_empty,RandomOracle.Tree.run_map]
          simp
      | some selected =>
          rcases selected with ⟨indices,opened⟩
          have sameFinish := finish_installOpened S metadata frontierFits roundSampler request frontend responses
            indices (openedColumns S indices opened)
            (StrandGhostMerkle.Tree.opening Codec SHA leaves (OrderedOpening.query indices).coordinates
              (fun index => nonces index.val)) SHA (OrderedOpening.query indices).coordinates
            (fun index => nonces index.val) (fun index => ToLeaf (openedColumns S indices opened index)) leaves
          dsimp only [indexedCodec,indexedDecoders] at sameFinish
          simp only [StrandGhostMerkle.Schedule.complete,prepare,disclosed,fullView,complete,
            StrandGhostMerkle.Observer.observe,Equiv.symm_apply_apply,RandomOracle.Tree.run_map,
            indexedCodec,indexedDecoders]
          split_ifs
          · simp only [sameFinish]
          · rfl

/-- Specialize the committed-column invariant to the prepared encoder's
selected-column interface. The empty-set branches cover parser and sampler
failure without imposing successful execution as a premise. -/
theorem disclosed_respondHonest (hdeg : 2*c.t-1 ≤ c.k)
    (batchingSamples : S.protocol.Answer → RuntimeVerifier.RawSamples S.binary S.protocol.P Public)
    (request : Request) (frontend : Body) (SHA : Strand.Oracle)
    (cells : Current.ZeroKnowledge.Backend.Cells B (ConcreteSetup.rows c S.binary.cells) (ConcreteSetup.width c))
    (tape : Backend.ProfileTape S.openings_lt hdeg S.nodes S.binary.cells)
    (after : Option (CanonicalRuntime.FormatOutput S.binary S.fmt) →
      RandomOracle.Tree Bytes Digest Observed postQueries) :
    Disclosed request frontend
        (respondHonest S metadata hdeg roundSampler batchingSamples request frontend SHA cells tape) SHA after =
      fun index => ToLeaf (committedColumns S hdeg cells tape index.val) := by
  generalize returned : respondHonest S metadata hdeg roundSampler batchingSamples request frontend SHA
    cells tape = result
  cases result with
  | none =>
      funext index
      exact False.elim (Finset.notMem_empty index.val index.property)
  | some result =>
      rcases result with ⟨responses,selection⟩
      cases selection with
      | none =>
          funext index
          exact False.elim (Finset.notMem_empty index.val index.property)
      | some selected =>
          rcases selected with ⟨indices,opened⟩
          funext index
          exact congrArg ToLeaf (congrFun
            (respondHonest_columns S hdeg metadata roundSampler batchingSamples request frontend SHA cells tape
              responses indices opened returned) index)

/-- The prepared tree makes only the caller's post-proof observer queries. -/
theorem prepare_run_congr (request : Request) (frontend : Body) (backend : Option (BackendOutput S))
    (captured first second : Strand.Oracle)
    (after : Option (CanonicalRuntime.FormatOutput S.binary S.fmt) →
      RandomOracle.Tree Bytes Digest Observed postQueries)
    (same : ∀ output, ∀ raw ∈ OracleWindow.queries (after output), first raw = second raw)
    (columns : (Prepare request frontend backend captured after).opened → Column)
    (opening : Merkle.Indexed.Opening c.n (Prepare request frontend backend captured after).opened
      (Fin c.n × MerkleNonce) Digest) :
    ((Prepare request frontend backend captured after).finish columns opening).run first =
      ((Prepare request frontend backend captured after).finish columns opening).run second := by
  have later (output) : (after output).run first = (after output).run second := by
    apply RandomOracle.Tree.run_congr_on_trace
    intro entry member
    exact (same output entry.1 (OracleWindow.trace_mem_queries (after output) second entry member)).trans
      (RandomOracle.Tree.trace_sound (after output) second entry member).symm
  cases backend with
  | none => simp only [prepare,RandomOracle.Tree.run_map,later]
  | some result =>
      rcases result with ⟨responses,selection⟩
      cases selection with
      | none => simp only [prepare,RandomOracle.Tree.run_map,later]
      | some selected =>
          rcases selected with ⟨indices,opened⟩
          simp only [prepare,RandomOracle.Tree.run_map,later]

end LfzkV2.Standalone.ZeroKnowledge.StrandCanonicalBackend
