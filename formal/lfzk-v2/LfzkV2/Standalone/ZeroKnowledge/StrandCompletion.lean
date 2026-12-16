import LfzkV2.Standalone.BodyEncoding
import LfzkV2.Standalone.StrandRuntime
import LfzkV2.Standalone.ProtocolWrites

/-! Complete-proof finalization for the strand runtime. The complete
canonical body contains terminal authentication before its final-node
input is derived. Its seal is PRF counter zero of that final node, not
the node digest used by the earlier transcript interface. -/
noncomputable section
namespace LfzkV2.Standalone.ZeroKnowledge.StrandCompletion
open LfzkV2.Current
open TranscriptV2 CanonicalPrefix QueryRuntime
open scoped Classical

variable {g : Standalone.Geometry} {F' : Type} {Authentication Key C : Type} {capacity blocks : ℕ}
local notation "Body" => Standalone.Body g F' Authentication
local notation "Proof" => Standalone.Proof g F' Authentication
local notation "PacketBlock" => QueryRuntime.Block capacity (ProtocolWrites.Fresh g F')
local notation "Point" => Replay.Point g F' Authentication Key PacketBlock

variable (wire : NodeWire) (bodyCodec : WholeCodec (Standalone.Body g F' Authentication))
variable (e : ProofBodyReplay.BodyEncoding (g := g) (F' := F')
  (Authentication := Authentication) (Context := Key) (Block := QueryRuntime.Block capacity (ProtocolWrites.Fresh g F')) (C := C))
variable (sample : Replay.Point g F' Authentication Key
  (QueryRuntime.Block capacity (ProtocolWrites.Fresh g F')) →
  Merkle.RandomOracle.Tree Strand.Word Strand.Digest (Option C) blocks)
variable (fallback : C) (initial : Digest)

def finish (body : Body) (SHA : Strand.Oracle) : Proof :=
  let H := StrandVerifier.oracle (StrandRuntime.history wire bodyCodec) sample fallback SHA
  let pending : Proof := ⟨body,fun _ => 0⟩
  let final := (e.encoding.chain initial).finalSealPoint pending H
  let node := StrandRuntime.history wire bodyCodec final
  ⟨body,SHA (Strand.Input.prf node.id (SHA node.input.encode) 0).encode⟩

@[simp] theorem finish_body (body : Body) (SHA : Strand.Oracle) :
    (finish wire bodyCodec e sample fallback initial body SHA).body = body := rfl

def Valid (proof : Proof) (SHA : Strand.Oracle) : Prop :=
  StrandVerifier.sealValid (StrandRuntime.history wire bodyCodec) sample fallback (e.encoding.chain initial) proof SHA

/-- The actual reconstructed runtime final point supplies the seal input.
No caller-selected final-message buffer or final-node digest is accepted. -/
theorem finish_valid (body : Body) (SHA : Strand.Oracle) :
    Valid wire bodyCodec e sample fallback initial (finish wire bodyCodec e sample fallback initial body SHA) SHA := by
  let H := StrandVerifier.oracle (StrandRuntime.history wire bodyCodec) sample fallback SHA
  have same := ProofBodyReplay.replay_same_body e initial
    (finish wire bodyCodec e sample fallback initial body SHA) (⟨body,fun _ => 0⟩ : Proof) rfl H g.roles.length
  rw [Valid,StrandVerifier.sealValid_iff]
  change SHA (Strand.Input.prf
    (StrandRuntime.history wire bodyCodec ((e.encoding.chain initial).input _)).id
    (SHA (StrandRuntime.history wire bodyCodec ((e.encoding.chain initial).input _)).input.encode) 0).encode = _
  rw [same]
  rfl

end LfzkV2.Standalone.ZeroKnowledge.StrandCompletion
