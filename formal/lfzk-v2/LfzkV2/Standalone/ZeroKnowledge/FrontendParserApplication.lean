import LfzkV2.Standalone.CanonicalRequest
import LfzkV2.Standalone.ZeroKnowledge.FrontendParser
import LfzkV2.Standalone.RuntimeAdaptive

/-! Canonical typed frontend bodies parse without an application-system
certificate (`Current.ZeroKnowledge.Frontend.ParserApplication` for one
field). Public topology fixes the message window; there is no adapter, so
the binary window does not depend on any challenge. The trace check remains
the actual check performed by the application decoder. -/
noncomputable section
set_option maxRecDepth 4096
namespace LfzkV2.Standalone.ZeroKnowledge.Frontend.ParserApplication
open LfzkV2.Current hiding LayerPayload
open LfzkV2.Current.ZeroKnowledge LfzkV2.Current.ZeroKnowledge.Frontend
open SumcheckV2 Standalone.ApplicationSetup
open scoped Classical

-- The frontend role lists are irrelevant here; unfolding them only slows unification.
attribute [local irreducible] LfzkV2.Current.Frontend.roles

variable {c : Standalone.CertifiedProfile} {B C : Type} [Field B] [Fintype B] [DecidableEq B] [Algebra (ZMod 2) B]
variable (S : Runtime c B)
variable {publicCount : ℕ} (fmt : Format S.g B publicCount)
variable (binaryRequest : (Fin publicCount → Bool) → Fin fmt.binaryPublic → B)
variable (metadata : fmt.RequestMetadata C)
variable (request : fmt.Request) (initial : Digest)
variable (proof : CanonicalRequest.Output (g := S.g) (F' := B))
variable (H : fmt.Point → Digest × C)
variable (samples : CompleteSimulation.Samples B C)
local notation "E" => fmt.encoding binaryRequest metadata request
local notation "point" => TranscriptV2.Chain.point (Replay.Encoding.chain E initial) proof H
  (Fin.val (Standalone.Geometry.batchingIndex S.g))
local notation "past" => Input.priorAnswers
  (TranscriptV2.Chain.point (Replay.Encoding.chain E initial) proof H
    (Fin.val (Standalone.Geometry.batchingIndex S.g))) H

theorem positions : ApplicationPrefix.packingIndex S.g < S.g.batchingIndex.val := by
  simp only [ApplicationPrefix.packingIndex,Standalone.Geometry.binaryStart,
    Standalone.Geometry.batchingIndex_val,Standalone.Geometry.backendPrefix,
    if_neg S.g.packingNontrivial.ne',List.length_append,List.length_cons,List.length_nil]
  omega

theorem binary_window {out input : ℕ} (circuit : Layered.Circuit B out input)
    (plan : FrontendSchedule.Plan B circuit) (same : S.g.binary = plan.frontend) :
    S.g.binaryStart+FrontendReplay.slots circuit ≤ S.g.batchingIndex.val := by
  rw [plan.slots_eq_roles_length .binary,← same]
  exact (positions S).le

theorem packing_degree : S.g.packingDegree = S.binary.degree := rfl

set_option backward.isDefEq.respectTransparency false in
theorem binary_success (s : BinaryPublic B) (plan : FrontendSchedule.Plan B s.circuit)
    (same : S.g.binary = plan.frontend) (hdegree : S.g.packingDegree = s.degree) : ∃ data,
    ApplicationPrefix.readBinary s hdegree id samples.binary samples.binaryNonzero samples.fallback
      point past = some data ∧
        data.U = fun i => (CompleteFrontendBody.packingEquiv S proof.body.packing).1 (Fin.cast hdegree.symm i) := by
  have window := binary_window S _ plan same
  have messages := Parser.messages fmt binaryRequest metadata request initial proof H
    plan same S.g.batchingIndex.val S.g.batchingIndex.isLt.le window
  have packed := Parser.strictAnswer fmt binaryRequest metadata request initial proof H
    S.g.batchingIndex.val S.g.batchingIndex.isLt.le (ApplicationPrefix.packingIndex S.g) (positions S)
  have U := Parser.read_packingU fmt binaryRequest metadata request initial proof H
    S.g.batchingIndex.val S.g.batchingIndex.isLt.le S.g.packingNontrivial.ne' (positions S).le
  have A := Parser.read_packingA fmt binaryRequest metadata request initial proof H
    S.g.batchingIndex.val S.g.batchingIndex.isLt.le le_rfl
  rw [CompleteFrontendBody.packingPair_eq S proof.body] at U A
  have rank := ((E).chain initial).point_rank proof H S.g.batchingIndex.isLt.le
  change Input.rank point = S.g.batchingIndex.val at rank
  unfold ApplicationPrefix.readBinary
  simp only [Option.map_id]
  erw [U,packed,A]
  simp only [Option.bind_eq_bind,Option.bind_some,Option.map_some]
  erw [if_pos (by erw [rank]; exact window),messages]
  exact ⟨_,rfl,rfl⟩

theorem decode_success (s : BinaryPublic B) (plan : FrontendSchedule.Plan B s.circuit)
    (same : S.g.binary = plan.frontend) (hdegree : S.g.packingDegree = s.degree)
    (trace : ∀ i, DualPacking.ArtinSchreier.traceF (F := B) (ZMod 2)
      ((CompleteFrontendBody.packingEquiv S proof.body.packing).1 i) = 0) :
    ∃ system, ApplicationPrefix.decodeChecked s hdegree id samples.binary samples.binaryNonzero
      samples.fallback point past = some system := by
  obtain ⟨data,hbinary,hU⟩ := binary_success S fmt binaryRequest metadata request initial proof H samples
    s plan same hdegree
  unfold ApplicationPrefix.decodeChecked
  erw [hbinary]
  change ∃ system, ApplicationSetup.decode s data = some system
  unfold ApplicationSetup.decode
  erw [dif_pos (by rw [hU]; intro i; exact trace _)]
  exact ⟨_,rfl⟩

theorem decode_requested (bits : Fin S.binary.nPublic → Bool)
    (trace : ∀ i, DualPacking.ArtinSchreier.traceF (F := B) (ZMod 2)
      ((CompleteFrontendBody.packingEquiv S proof.body.packing).1 i) = 0) :
    ∃ system, ApplicationPrefix.decodeChecked (RuntimeAdaptive.binaryWithBits S.binary bits)
      (packing_degree S) id samples.binary samples.binaryNonzero samples.fallback point past = some system :=
  decode_success S fmt binaryRequest metadata request initial proof H samples
    (RuntimeAdaptive.binaryWithBits S.binary bits) S.plan rfl (packing_degree S) trace

end LfzkV2.Standalone.ZeroKnowledge.Frontend.ParserApplication
