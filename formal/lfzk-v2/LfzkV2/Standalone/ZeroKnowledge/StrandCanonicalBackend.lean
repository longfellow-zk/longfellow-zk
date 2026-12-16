import LfzkV2.Standalone.CanonicalRequest
import LfzkV2.Standalone.RuntimeVerifier
import LfzkV2.Standalone.ZeroKnowledge.CompleteCanonicalReaders
import LfzkV2.Standalone.ZeroKnowledge.CompletePublicBody
import LfzkV2.Standalone.ZeroKnowledge.BackendAdaptive
import LfzkV2.Standalone.ZeroKnowledge.StrandGhostMerkleDomains

/-! Public backend completion for the numbered runtime
(`Current.ZeroKnowledge.StrandCanonicalBackend` for one field). The H/Z
response is constructed before the actual opening reader is run. The
reader's result selects the correction-normalized physical columns; its PRF
row is never resampled or programmed. Canonical completion receives only
those columns, their authentication and the actual public frontend body. -/
noncomputable section
namespace LfzkV2.Standalone.ZeroKnowledge.StrandCanonicalBackend
open LfzkV2.Current LfzkV2.Current.ZeroKnowledge
open RecursivePolygero Merkle Merkle.MH LigeroFamily TranscriptV2
open scoped Classical

variable {c : Standalone.CertifiedProfile} {B : Type} [Field B] [Fintype B] [DecidableEq B] [Algebra (ZMod 2) B]
variable (S : Runtime c B)
local notation "Cfg" => S.protocol.cfg
local notation "Body" => Standalone.Body S.g B (OpeningBody.Authentication S.g)
local notation "Point" => S.fmt.Point
local notation "Request" => S.fmt.Request
local notation "Public" => CompleteCanonicalVerifier.publicConfig S
local notation "First" => RuntimeVerifier.first S.binary S.protocol.P Public
abbrev PhysicalColumn := Fin (ConcreteSetup.rows c S.binary.cells+3) → B
local notation "Physical" => PhysicalColumn S
abbrev Responses := Backend.Adaptive.Responses (F := B) (r := c.t) (w := ConcreteSetup.width c) (s := c.s)
local notation "Resp" => Responses (c := c) (B := B)

theorem heapDepth_le (n : ℕ) : Heap.heapDepth n ≤ Nat.clog 2 n := by
  unfold Heap.heapDepth
  rw [Nat.log2_eq_log_two]
  by_cases zero : 2*n-1 = 0
  · rw [zero,Nat.log_zero_right]
    exact Nat.zero_le _
  · have bound : 2*n-1 < 2^(Nat.clog 2 n+1) := by
      have := Nat.le_pow_clog (by norm_num : 1 < 2) n
      rw [pow_succ]
      omega
    exact Nat.lt_succ_iff.mp (Nat.log_lt_of_lt_pow zero bound)

variable {blocks : ℕ}

def logicalOracle (sampler : Point → Merkle.RandomOracle.Tree Strand.Word Strand.Digest (Option S.protocol.Answer) blocks)
    (fallback : S.protocol.Answer) (SHA : Strand.Oracle) : Point → Digest × S.protocol.Answer :=
  StrandVerifier.oracle (StrandRuntime.history S.fmt.wire S.fmt.body) sampler fallback SHA

theorem logicalOracle_congr_reads (sampler : Point → Merkle.RandomOracle.Tree Strand.Word Strand.Digest (Option S.protocol.Answer) blocks)
    (fallback : S.protocol.Answer) (SHA SHA' : Strand.Oracle)
    (agree : @StrandReadWindow.Agree Point (StrandRuntime.history S.fmt.wire S.fmt.body) SHA SHA') :
    logicalOracle S sampler fallback SHA = logicalOracle S sampler fallback SHA' :=
  StrandReadWindow.Agree.oracle _ sampler fallback agree

theorem logicalOracle_congr (sampler : Point → Merkle.RandomOracle.Tree Strand.Word Strand.Digest (Option S.protocol.Answer) blocks)
    (fallback : S.protocol.Answer) (SHA SHA' : Strand.Oracle)
    (agree : ∀ input : Strand.Input, SHA input.encode = SHA' input.encode) :
    logicalOracle S sampler fallback SHA = logicalOracle S sampler fallback SHA' :=
  StrandGhostMerkle.Domains.oracle_congr _ sampler fallback SHA SHA' agree

def responseBody (frontend : Body) (response : Resp) : Body :=
  { frontend with
    binaryBackend := { frontend.binaryBackend with
      response := RuntimeVerifier.wireResponses S.binary S.protocol.P Public response } }

variable (metadata : S.fmt.RequestMetadata S.protocol.Answer)

/-- Read the actual round stream after binding the complete response array.
Replay uses a dummy value after sampler failure only to finish locating the
rounds. Reject that replay before returning any opening. Each check uses the
same numbered oracle inputs as the original read. -/
def select (roundSampler : Point → Merkle.RandomOracle.Tree Strand.Word Strand.Digest (Option S.protocol.Answer) blocks)
    (request : Request) (frontend : Body) (SHA : Strand.Oracle) (response : Resp) :
    Option (Fin c.t ↪ Fin c.n) :=
  let encoding := CompleteCanonicalVerifier.encoding S metadata request
  let body := responseBody S frontend response
  let H := logicalOracle S roundSampler (Cfg).fallback SHA
  let replay := (encoding.encoding.chain (Cfg).initialLink).point ⟨body,fun _ => 0⟩ H
  let history : Point → Strand.History := StrandRuntime.history S.fmt.wire S.fmt.body
  let point := replay S.g.openingIndex
  let node := history point
  if ∀ i : Fin S.g.openingIndex.val,
      TranscriptV2.StrandVerifier.sampled history roundSampler SHA (replay i.val) then
    let values := (roundSampler point).run fun counter => SHA (Strand.Input.prf node.id (SHA node.input.encode) counter).encode
    values.1.map (Cfg).sample
  else none

theorem select_congr_reads
    (roundSampler : Point → Merkle.RandomOracle.Tree Strand.Word Strand.Digest (Option S.protocol.Answer) blocks)
    (request : Request) (frontend : Body) (SHA SHA' : Strand.Oracle)
    (agree : @StrandReadWindow.Agree Point (StrandRuntime.history S.fmt.wire S.fmt.body) SHA SHA') :
    select S metadata roundSampler request frontend SHA = select S metadata roundSampler request frontend SHA' := by
  funext response
  have stream := StrandReadWindow.Agree.stream _ agree
  simp only [select,logicalOracle_congr_reads S roundSampler (Cfg).fallback SHA SHA' agree,
    TranscriptV2.StrandVerifier.sampled,stream]

theorem select_congr
    (roundSampler : Point → Merkle.RandomOracle.Tree Strand.Word Strand.Digest (Option S.protocol.Answer) blocks)
    (request : Request) (frontend : Body) (SHA SHA' : Strand.Oracle)
    (agree : ∀ input : Strand.Input, SHA input.encode = SHA' input.encode) :
    select S metadata roundSampler request frontend SHA = select S metadata roundSampler request frontend SHA' := by
  funext response
  have stream (node : Strand.History) :
      (fun counter => SHA (Strand.Input.prf node.id (SHA node.input.encode) counter).encode) =
        (fun counter => SHA' (Strand.Input.prf node.id (SHA' node.input.encode) counter).encode) := by
    funext counter
    rw [agree node.input,agree]
  simp only [select,logicalOracle_congr S roundSampler (Cfg).fallback SHA SHA' agree,
    TranscriptV2.StrandVerifier.sampled,stream]

abbrev BackendOutput := Backend.Adaptive.Output (F := B) (w := ConcreteSetup.width c)
  (nw := ConcreteSetup.rows c S.binary.cells) (s := c.s) (OrderedOpening.query (n := c.n) (t := c.t))

/-- Expose the fixed backend geometry at the canonical-reader boundary. -/
def typedStatement (statement : JointResponse.Statement (First).participant) :
    LigeroFamily.ConstraintSystem B (ConcreteSetup.rows c S.binary.cells) 0 (ConcreteSetup.width c)
      (Fin (Cfg).countBinary) :=
  statement

/-- The type normalization preserves the existing statement-truth proof. -/
theorem typedStatement_holds (statement : JointResponse.Statement (First).participant)
    (cells : Backend.Cells B (ConcreteSetup.rows c S.binary.cells) (ConcreteSetup.width c))
    (truth : statement.Satisfies (Backend.logical cells)) :
    (typedStatement S statement).Satisfies (Backend.logical cells) :=
  truth

/-- The batching reader supplies exactly these equation and row weights. -/
def typedCoin (coin : JointResponse.Coin (First).participant) :
    RecursivePolygero.Local.Polygero.Coin B (Fin (Cfg).countBinary) (ConcreteSetup.rows c S.binary.cells) 0 c.s :=
  coin

variable (hdeg : 2*c.t-1 ≤ c.k)

/-- The backend pivot: the first logical coordinate. -/
def pivot : Fin (ConcreteSetup.width c) := ⟨0,ConcreteSetup.width_pos S.openings_lt⟩

/-- This sampler receives no logical cell vector or satisfying witness.
The actual public statement and batching answer are read from the frontend. -/
def respond (roundSampler : Point → Merkle.RandomOracle.Tree Strand.Word Strand.Digest (Option S.protocol.Answer) blocks)
    (batchingSamples : S.protocol.Answer → RuntimeVerifier.RawSamples S.binary S.protocol.P Public)
    (request : Request) (frontend : Body) (SHA : Strand.Oracle)
    (tape : Backend.ProfileTape S.openings_lt hdeg S.nodes S.binary.cells) :
    Option (BackendOutput S) := do
  let H := logicalOracle S roundSampler (Cfg).fallback SHA
  let data ← CompleteCanonicalVerifier.statementAt S metadata request frontend H
  let coin := typedCoin S (CompleteCanonicalVerifier.batchingCoin S metadata batchingSamples request frontend H)
  pure (Backend.Adaptive.simulate (Backend.profileGeometry S.openings_lt hdeg S.nodes)
    (Backend.reference S.openings_lt) (pivot S) (typedStatement S data.2.statement) coin OrderedOpening.query
    (select S metadata roundSampler request frontend SHA) tape)

theorem respond_congr_reads
    (roundSampler : Point → Merkle.RandomOracle.Tree Strand.Word Strand.Digest (Option S.protocol.Answer) blocks)
    (batchingSamples : S.protocol.Answer → RuntimeVerifier.RawSamples S.binary S.protocol.P Public)
    (request : Request) (frontend : Body) (SHA SHA' : Strand.Oracle)
    (tape : Backend.ProfileTape S.openings_lt hdeg S.nodes S.binary.cells)
    (agree : @StrandReadWindow.Agree Point (StrandRuntime.history S.fmt.wire S.fmt.body) SHA SHA') :
    respond S metadata hdeg roundSampler batchingSamples request frontend SHA tape =
      respond S metadata hdeg roundSampler batchingSamples request frontend SHA' tape := by
  simp only [respond,logicalOracle_congr_reads S roundSampler (Cfg).fallback SHA SHA' agree,
    select_congr_reads S metadata roundSampler request frontend SHA SHA' agree]

/-- Actual physical rows u,m,witness,fstar are encoded using the same tuple
leaf equivalence as the runtime codec. Only the selected columns are read. -/
def openedColumns (indices : Fin c.t ↪ Fin c.n)
    (opened : Backend.Adaptive.Opened (F := B) (nw := ConcreteSetup.rows c S.binary.cells)
      (OrderedOpening.query indices)) :
    (OrderedOpening.query indices).coordinates → Physical :=
  fun index => (Current.OpeningBody.leafEquiv B (ConcreteSetup.rows c S.binary.cells)).symm
    (opened.1 index,opened.2 index)

abbrev Leaf := (RuntimeVerifier.Family S.binary S.protocol.P Public).Leaf

def leafEquiv : Physical ≃ Leaf S := MerkleWireCodec.physicalLeafEquiv (First).participant

/-- Order the physical rows and nonces for serialization. Merkle hashing
uses the same columns with their checked indices attached to the salts. -/
def rawOpening (indices : Fin c.t ↪ Fin c.n)
    (columns : (OrderedOpening.query indices).coordinates → Physical)
    (opening : Opening c.n (OrderedOpening.query indices).coordinates (Fin c.n × MerkleNonce) Digest) :=
  CompletePublicBody.ordered indices columns ⟨fun index => (opening.nonce index).2,opening.frontierValue⟩

variable (frontierFits : c.t*(Nat.clog 2 c.n+1) ≤ 2^32-1)

include frontierFits in
theorem capacity (indices : Fin c.t ↪ Fin c.n)
    (columns : (OrderedOpening.query indices).coordinates → Physical)
    (opening : Opening c.n (OrderedOpening.query indices).coordinates (Fin c.n × MerkleNonce) Digest) :
    (rawOpening S indices columns opening).frontier.length ≤ OpeningBody.frontierCapacity S.g := by
  have bound := CompletePublicBody.ordered_frontier_bound indices columns
    ⟨fun index => (opening.nonce index).2,opening.frontierValue⟩
  have depth : c.t*(Heap.heapDepth c.n+1) ≤ c.t*(Nat.clog 2 c.n+1) :=
    Nat.mul_le_mul_left _ (Nat.succ_le_succ (heapDepth_le c.n))
  have fits : c.t*(Heap.heapDepth c.n+1) ≤ OpeningBody.frontierCapacity S.g := by
    unfold OpeningBody.frontierCapacity
    change _ ≤ min (2^32-1) (c.t*(Nat.clog 2 c.n+1))
    exact le_min (depth.trans frontierFits) depth
  exact bound.trans fits

/-- The complete body owns actual opened rows, nonces and frontier. The
mandatory final seal is computed by the same encoder as verifier replay. -/
def finish (roundSampler : Point → Merkle.RandomOracle.Tree Strand.Word Strand.Digest (Option S.protocol.Answer) blocks)
    (request : Request) (frontend : Body) (response : Resp) (indices : Fin c.t ↪ Fin c.n)
    (columns : (OrderedOpening.query indices).coordinates → Physical)
    (opening : Opening c.n (OrderedOpening.query indices).coordinates (Fin c.n × MerkleNonce) Digest)
    (SHA : Strand.Oracle) : CanonicalRuntime.FormatOutput S.binary S.fmt :=
  let raw := rawOpening S indices columns opening
  let full := CompletePublicBody.fillRows frontend
    (RuntimeVerifier.wireResponses S.binary S.protocol.P Public response)
    (fun row query => (Cfg).binaryField.symm
      ((raw.values (Fin.cast (Cfg).openings query)) (Fin.cast (congrArg (·+3) (Cfg).binaryRows) row)))
    (fun query => raw.nonce (Fin.cast (Cfg).openings query)) raw.frontier
    (capacity S frontierFits indices columns opening)
  let encoding := CompleteCanonicalVerifier.encoding S metadata request
  ⟨request,StrandCompletion.finish S.fmt.wire S.fmt.body encoding roundSampler (Cfg).fallback (Cfg).initialLink
    full SHA⟩

theorem finish_valid
    (roundSampler : Point → Merkle.RandomOracle.Tree Strand.Word Strand.Digest (Option S.protocol.Answer) blocks)
    (request : Request) (frontend : Body) (response : Resp) (indices : Fin c.t ↪ Fin c.n)
    (columns : (OrderedOpening.query indices).coordinates → Physical)
    (opening : Opening c.n (OrderedOpening.query indices).coordinates (Fin c.n × MerkleNonce) Digest)
    (SHA : Strand.Oracle) :
    StrandCompletion.Valid S.fmt.wire S.fmt.body (CompleteCanonicalVerifier.encoding S metadata request)
      roundSampler (Cfg).fallback (Cfg).initialLink
      (finish S metadata frontierFits roundSampler request frontend response indices columns opening SHA).proof SHA := by
  exact StrandCompletion.finish_valid _ _ _ _ _ _ _ _

theorem finish_oracle_congr_reads
    (roundSampler : Point → Merkle.RandomOracle.Tree Strand.Word Strand.Digest (Option S.protocol.Answer) blocks)
    (request : Request) (frontend : Body) (response : Resp) (indices : Fin c.t ↪ Fin c.n)
    (columns : (OrderedOpening.query indices).coordinates → Physical)
    (opening : Opening c.n (OrderedOpening.query indices).coordinates (Fin c.n × MerkleNonce) Digest)
    (SHA SHA' : Strand.Oracle)
    (agree : @StrandReadWindow.Agree Point (StrandRuntime.history S.fmt.wire S.fmt.body) SHA SHA') :
    finish S metadata frontierFits roundSampler request frontend response indices columns opening SHA =
      finish S metadata frontierFits roundSampler request frontend response indices columns opening SHA' := by
  unfold finish
  apply congrArg (fun proof => (⟨request,proof⟩ : CanonicalRuntime.FormatOutput S.binary S.fmt))
  exact StrandGhostMerkle.Domains.finish_congr_reads _ _ _ _ _ _ _ SHA SHA' agree

theorem finish_oracle_congr
    (roundSampler : Point → Merkle.RandomOracle.Tree Strand.Word Strand.Digest (Option S.protocol.Answer) blocks)
    (request : Request) (frontend : Body) (response : Resp) (indices : Fin c.t ↪ Fin c.n)
    (columns : (OrderedOpening.query indices).coordinates → Physical)
    (opening : Opening c.n (OrderedOpening.query indices).coordinates (Fin c.n × MerkleNonce) Digest)
    (SHA SHA' : Strand.Oracle) (agree : ∀ input : Strand.Input, SHA input.encode = SHA' input.encode) :
    finish S metadata frontierFits roundSampler request frontend response indices columns opening SHA =
      finish S metadata frontierFits roundSampler request frontend response indices columns opening SHA' := by
  unfold finish
  apply congrArg (fun proof => (⟨request,proof⟩ : CanonicalRuntime.FormatOutput S.binary S.fmt))
  exact StrandGhostMerkle.Domains.finish_congr _ _ _ _ _ _ _ SHA SHA' agree

end LfzkV2.Standalone.ZeroKnowledge.StrandCanonicalBackend
