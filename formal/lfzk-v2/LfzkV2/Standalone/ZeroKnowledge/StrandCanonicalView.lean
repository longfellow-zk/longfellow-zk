import LfzkV2.Standalone.CanonicalRequest
import LfzkV2.Standalone.ZeroKnowledge.StrandCanonicalBridge
import LfzkV2.Current.ZeroKnowledge.StrandGhostMerkleSchedule

/-! Literal public completion and raw observer view for the remaining
pointwise coupling (`Current.ZeroKnowledge.StrandCanonicalBackend` view for
one field). No private cell vector or witness enters this encoder. -/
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
local notation "First" => RuntimeVerifier.first S.binary S.protocol.P Public
variable (metadata : S.fmt.RequestMetadata S.protocol.Answer)
variable (frontierFits : c.t*(Nat.clog 2 c.n+1) ≤ 2^32-1)

def codec := MerkleWireCodec.codec (First).participant S.fmt.scalars S.protocol.cfg.binaryField
  S.fmt.jointContext S.columnsFit

def decoders := MerkleWireCodec.decoders (First).participant S.fmt.scalars S.protocol.cfg.binaryField
  S.fmt.jointContext S.columnsFit

def complete
    (roundSampler : Point → Merkle.RandomOracle.Tree Strand.Word Strand.Digest (Option S.protocol.Answer) blocks)
    (request : Request) (prior : List (Bytes × Digest))
    (leaves : Fin c.n → Digest) (nonces : Fin c.n → MerkleNonce)
    (frontend : Body) (backend : Option (BackendOutput S)) (SHA : Strand.Oracle) :
    Option (CanonicalRuntime.FormatOutput S.binary S.fmt) × Strand.Oracle :=
  match backend with
  | none | some (_,none) => (none,SHA)
  | some (responses,some ⟨indices,opened⟩) =>
    let Q := (OrderedOpening.query indices).coordinates
    let physical := openedColumns S indices opened
    let columns := fun index : Q => leafEquiv S (physical index)
    let revealed := fun index : Q => nonces index.val
    if ∀ entry ∈ prior, ∀ index : Q,
        entry.1 ≠ (codec S).leafEnc ((index.val,revealed index),columns index) then
      let updated := StrandGhostMerkle.Tree.installOpened (codec S) (decoders S) SHA Q revealed columns leaves
      let opening := StrandGhostMerkle.Tree.opening (codec S) SHA leaves Q revealed
      (some (finish S metadata frontierFits roundSampler request frontend responses indices physical opening
        updated),updated)
    else (none,SHA)

variable {Context Observed : Type} {postQueries : ℕ}

def fullView
    (roundSampler : Point → Merkle.RandomOracle.Tree Strand.Word Strand.Digest (Option S.protocol.Answer) blocks)
    (request : Request) (context : Context) (prior : List (Bytes × Digest))
    (after : Option (CanonicalRuntime.FormatOutput S.binary S.fmt) →
      Merkle.RandomOracle.Tree Bytes Digest Observed postQueries)
    (leaves : Fin c.n → Digest) (nonces : Fin c.n → MerkleNonce)
    (frontend : Body) (backend : Option (BackendOutput S)) (SHA : Strand.Oracle) :=
  let result := complete S metadata frontierFits roundSampler request prior leaves nonces frontend backend SHA
  let later := (after result.1).run result.2
  ((context,prior),((result.1,later.1),later.2))

/-- The nonce-independent stage of canonical completion. The selector has
already read the complete H/Z response. Authentication supplies only the
chosen columns and their nonces to the continuation. The raw oracle passed
here is the extension of the public non-leaf oracle at the hiding boundary. -/
def prepare
    (roundSampler : Point → Merkle.RandomOracle.Tree Strand.Word Strand.Digest (Option S.protocol.Answer) blocks)
    (request : Request) (frontend : Body) (backend : Option (BackendOutput S))
    (SHA : Strand.Oracle)
    (after : Option (CanonicalRuntime.FormatOutput S.binary S.fmt) →
      Merkle.RandomOracle.Tree Bytes Digest Observed postQueries) :
    StrandGhostMerkle.Schedule.Prepared c.n MerkleNonce (Leaf S) Digest Bytes
      (Option (CanonicalRuntime.FormatOutput S.binary S.fmt) × Observed) postQueries :=
  match backend with
  | none | some (_,none) =>
      { opened := ∅
        finish := fun _ _ => (after none).map fun observed => (none,observed) }
  | some (responses,some ⟨indices,_⟩) =>
      { opened := (OrderedOpening.query indices).coordinates
        finish := fun columns opening =>
          let physical := fun index => (leafEquiv S).symm (columns index)
          let output := finish S metadata frontierFits roundSampler request frontend responses indices
            physical opening SHA
          (after (some output)).map fun observed => (some output,observed) }

/-- Leaf-only oracle programming preserves the entire prepared encoder. -/
theorem prepare_oracle_congr_reads
    (roundSampler : Point → Merkle.RandomOracle.Tree Strand.Word Strand.Digest (Option S.protocol.Answer) blocks)
    (request : Request) (frontend : Body) (backend : Option (BackendOutput S))
    (SHA SHA' : Strand.Oracle)
    (after : Option (CanonicalRuntime.FormatOutput S.binary S.fmt) →
      Merkle.RandomOracle.Tree Bytes Digest Observed postQueries)
    (agree : @StrandReadWindow.Agree Point (StrandRuntime.history S.fmt.wire S.fmt.body) SHA SHA') :
    prepare S metadata frontierFits roundSampler request frontend backend SHA after =
      prepare S metadata frontierFits roundSampler request frontend backend SHA' after := by
  cases backend with
  | none => rfl
  | some result =>
      rcases result with ⟨responses,selection⟩
      cases selection with
      | none => rfl
      | some selected =>
          rcases selected with ⟨indices,opened⟩
          dsimp only [prepare]
          congr 1
          funext columns opening
          rw [finish_oracle_congr_reads S metadata frontierFits roundSampler request frontend responses indices _
            opening SHA SHA' agree]

theorem prepare_oracle_congr
    (roundSampler : Point → Merkle.RandomOracle.Tree Strand.Word Strand.Digest (Option S.protocol.Answer) blocks)
    (request : Request) (frontend : Body) (backend : Option (BackendOutput S))
    (SHA SHA' : Strand.Oracle)
    (after : Option (CanonicalRuntime.FormatOutput S.binary S.fmt) →
      Merkle.RandomOracle.Tree Bytes Digest Observed postQueries)
    (agree : ∀ input : Strand.Input, SHA input.encode = SHA' input.encode) :
    prepare S metadata frontierFits roundSampler request frontend backend SHA after =
      prepare S metadata frontierFits roundSampler request frontend backend SHA' after := by
  cases backend with
  | none => rfl
  | some result =>
      rcases result with ⟨responses,selection⟩
      cases selection with
      | none => rfl
      | some selected =>
          rcases selected with ⟨indices,opened⟩
          dsimp only [prepare]
          congr 1
          funext columns opening
          rw [finish_oracle_congr S metadata frontierFits roundSampler request frontend responses indices _
            opening SHA SHA' agree]

end LfzkV2.Standalone.ZeroKnowledge.StrandCanonicalBackend
