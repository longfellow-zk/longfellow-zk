import LfzkV2.Standalone.Soundness.Transport
import LfzkV2.Standalone.StrandAcceptedPath
import LfzkV2.Current.StrandCutObservation
import Merkle.QueryTable

/-! Extraction from the raw query trace, with no oracle. The extractor reads
the submitted output and a raw trace: SHA inputs with their answers, in order,
the adversary's queries followed by the verifier's on the submitted proof.
The commitment cut of the submitted context comes from the trace
(`StrandCutObservation.logCut`). Every answer that decoding reads, the node
digests and PRF words that give the sumcheck challenges rebuilding the
statement and the backend challenge identifying the good columns, is looked up
at its first occurrence in the trace (`traceOracle`). Verification queries
each of them, so decoding agrees with the verifier's replay; outside the hash
exception the adversary queried the proof's root node, which ends the cut
before any verifier query (`traceRecover_eq`). -/
noncomputable section
namespace LfzkV2.Standalone.Soundness.Runtime
open LfzkV2.Current
open Standalone.Application Standalone.ApplicationSetup CanonicalPrefix QueryRuntime RecursivePolygero
open Merkle Merkle.Indexed Merkle.RandomOracle TranscriptV2
open scoped Classical
attribute [local instance] idealLeafInhabited runtimeLeafInhabited

/-! ### The cut of an appended trace -/

section Cut
variable {P T Key : Type} [DecidableEq P]

/-- Queries appended after a fresh node that ends the cut leave the scan
unchanged, whatever entries were recorded before it. -/
theorem scan_append (schema : Strand.History.Codec T) (bytes : P → Framing.Bytes) (context : T → Key)
    (key : Key) (raw : P)
    (stops : ∀ past, (StrandSearch.decode schema bytes past raw).map context = some key) :
    ∀ (known : P → Option Digest) (past : List Strand.Entry)
      (first rest : List (StrandCoupling.Point P Strand.PrfKey Strand.Word × Digest)),
      known raw = none → (∃ digest, (.inl raw,digest) ∈ first) →
      StrandCutObservation.scan schema bytes context key known past (first ++ rest) =
        StrandCutObservation.scan schema bytes context key known past first := by
  intro known past first rest fresh queried
  induction first generalizing known past with
  | nil =>
      obtain ⟨_,member⟩ := queried
      cases member
  | cons head tail ih =>
      rcases head with ⟨input,answer⟩
      -- An entry other than the node itself leaves the node in the tail.
      have later (other : input ≠ .inl raw) : ∃ digest, (.inl raw,digest) ∈ tail := by
        obtain ⟨digest,member⟩ := queried
        rcases List.mem_cons.mp member with same | inTail
        · exact absurd (congrArg Prod.fst same).symm other
        · exact ⟨digest,inTail⟩
      cases input with
      | inr prf =>
          simp only [List.cons_append,StrandCutObservation.scan]
          exact ih known past fresh (later Sum.inl_ne_inr.symm)
      | inl address =>
          cases found : known address with
          | some value =>
              have differ : address ≠ raw := fun same => by
                rw [same,fresh] at found
                cases found
              simp only [List.cons_append,StrandCutObservation.scan,found]
              exact ih known past fresh (later fun same => differ (Sum.inl.inj same))
          | none =>
              simp only [List.cons_append,StrandCutObservation.scan,found]
              by_cases stop : (StrandSearch.decode schema bytes past address).map context = some key
              · rw [if_pos stop,if_pos stop]
              · rw [if_neg stop,if_neg stop]
                have differ : address ≠ raw := fun same => by
                  subst same
                  exact stop (stops past)
                congr 1
                apply ih
                · rw [Function.update_of_ne differ.symm]
                  exact fresh
                · exact later fun same => differ (Sum.inl.inj same)

/-- The cut of a log is unchanged by appending queries once the log contains
a node that ends the cut whatever was recorded before it. -/
theorem logCut_append (schema : Strand.History.Codec T) (context : T → Key) (key : Key)
    (first rest : List (Bytes × Digest)) (history : Strand.History)
    (stops : ∀ past, (StrandSearch.decode schema (fun point : Strand.OtherPoint => point.val) past
      history.nodePoint).map context = some key)
    (queried : Merkle.QueryTable.Known first history.input.encode) :
    StrandCutObservation.logCut schema context key (first ++ rest) =
      StrandCutObservation.logCut schema context key first := by
  unfold StrandCutObservation.logCut StrandCutObservation.byteCut
  rw [List.map_append]
  congr 1
  apply scan_append schema _ context key history.nodePoint stops
  · rfl
  · obtain ⟨digest,member⟩ := queried
    have point : Strand.rawPoint history.input.encode = .inl history.nodePoint :=
      Strand.rawPoint_bytes (.inl history.nodePoint)
    exact ⟨digest,List.mem_map.mpr ⟨(history.input.encode,digest),member,by rw [point]⟩⟩

end Cut

/-! ### The extractor -/

/-- The SHA answers a raw trace determines: each input is answered from its
first entry, and an input the trace does not contain by zero. -/
def traceOracle (trace : List (Bytes × Digest)) (raw : Bytes) : Digest :=
  (Merkle.QueryTable.answer trace raw).getD 0

theorem traceOracle_eq (trace : List (Bytes × Digest)) (SHA : Bytes → Digest)
    (sound : ∀ qa ∈ trace, qa.2 = SHA qa.1) (raw : Bytes) (known : Merkle.QueryTable.Known trace raw) :
    traceOracle trace raw = SHA raw := by
  unfold traceOracle
  rw [Merkle.QueryTable.answer_of_mem trace SHA (fun entry member => (sound entry member).symm) raw known]
  rfl

variable {c : Standalone.CertifiedProfile} {g : Standalone.Geometry} {F' : Type} {B : Type}
variable [Field B] [Fintype B] [DecidableEq B] [Algebra (ZMod 2) B]
variable [Fintype F']
variable {blocks : ℕ}
variable (E : Protocol.Setup c g F' B )
variable (D : Protocol.SamplerData E blocks)
variable [Inhabited (Fin c.n × MerkleNonce)]
variable [leafDefault : Inhabited (Joint.Single.family E.First).Leaf]

local notation "View" => Protocol.Execution.View E.Output ((E.Output × Chain.State (E.chain)) × Digest)
  (E.fmt.Key)
local notation "decodeView" => Protocol.Observation.decoded E.binary E.P (E.wire) (E.earlier) E.fmt.wire E.bodyCodec D.execution.sample
  E.hashPublic E.draw
local notation "decision" => Protocol.Observation.decision E.binary E.P (E.wire) (E.earlier) E.fmt.wire E.bodyCodec D.execution.sample E.merkleCodec id
  E.hashPublic E.draw
local notation "hashBad" => Soundness.Recovery.hashException E.binary E.P E.fmt (E.ideal) E.binaryCount E.metadata
  E.columnsFit D.execution.sample E.draw
local notation "ordinary" => StrandVerifier.oracle E.binary E.P (E.wire) E.fmt.wire E.bodyCodec D.execution.sample
local notation "decodeAt" => RuntimeAdaptiveVerifier.decode E.binary E.P (E.wire) (E.earlier) E.hashPublic E.draw
local notation "encodings" => RuntimeAdaptiveVerifier.encodings E.binary E.P (E.wire) (E.earlier)
local notation "keyOf" => fun (output : E.Output) => Replay.Encoding.context
  (encodings (RuntimeAdaptive.Output.request output)) (RuntimeAdaptive.Output.proof output)
local notation "history" => StrandRuntime.history E.fmt.wire E.bodyCodec
local notation "M" => RuntimeAdaptiveVerifier.chain E.binary E.P (E.wire) (E.earlier)

/-- The tuple committed at `key`, read from the cut of a raw query log. -/
def logTuple (key : E.fmt.Key) (log : List (Bytes × Digest)) : JointResponse.Oracle E.First :=
  Joint.Single.oracleEquiv E.First
    ((Joint.Single.family E.First).indexedOracle E.merkleDecoders (E.fmt.root key)
      (StrandCutObservation.logCut E.fmt.schema E.fmt.key key log))

/-- Transcript-assisted extraction from a submitted output and a raw trace:
decode the statement, coin and query from the challenges the trace's answers
determine, then uniquely decode the tuple committed at the trace's cut
(`Application.StatementData.recover`). It takes no oracle. -/
def traceRecover (output : E.Output) (trace : List (Bytes × Digest)) :
    Option (WitnessSelection.Candidate B E.binary.Original) :=
  (decodeAt output (ordinary (traceOracle trace))).bind fun decoded =>
    decoded.statement.recover (logTuple E (keyOf output) trace)
      decoded.coin (RuntimeVerifier.responses E.binary E.P (E.wire) output.proof)

omit [Fintype F'] [Inhabited (Fin c.n × MerkleNonce)] leafDefault in
/-- The proof's root node ends the cut of its own context, whatever was
recorded before it: a root history needs no parent, and it parses to a packet
value whose key is the proof's context. -/
theorem root_stops (bodyFits : E.fmt.bodyBound ≤ CanonicalPrefix.maxLength) (output : E.Output)
    (H : E.Point → Digest × E.Answer) (past : List Strand.Entry) :
    (StrandSearch.decode E.fmt.schema (fun point : Strand.OtherPoint => point.val) past
      (history ((M).point output H 0)).nodePoint).map E.fmt.key = some (keyOf output) := by
  obtain ⟨value,canonical⟩ := StrandAcceptedPath.point_canonical E.binary E.P E.fmt E.ideal E.binaryCount
    E.metadata bodyFits output H 0 (Nat.zero_le _)
  obtain ⟨message,root⟩ := StrandRuntime.history_root E.fmt.wire E.bodyCodec ((M).point output H 0)
    ((M).point_rank output H (Nat.zero_le _))
  have parsed : E.fmt.schema.decode (history ((M).point output H 0)) = some value := by
    rw [← canonical]
    exact Format.history_codec E.fmt value
  have decoded : StrandSearch.decode E.fmt.schema (fun point : Strand.OtherPoint => point.val) past
      (history ((M).point output H 0)).nodePoint = some value := by
    have unfolded : Strand.unfoldNode past (Strand.History.root message).input.encode =
        some (.root message) := by
      unfold Strand.unfoldNode
      rw [Strand.Input.decode_encode _ (Strand.History.valid _)]
      rfl
    unfold StrandSearch.decode
    rw [Strand.History.nodePoint]
    dsimp only
    rw [root,unfolded]
    change E.fmt.schema.decode (Strand.History.root message) = some value
    rw [← root]
    exact parsed
  rw [decoded,Option.map_some]
  congr 1
  rw [← Format.toPoint_context,canonical,RuntimeAdaptiveVerifier.point_eq]
  exact Replay.Encoding.point_context _ _ _ _ _

omit [Fintype F'] in
/-- On an accepted proof outside the hash exception, extraction from a raw
trace equals extraction from the verifier's replay with the oracle, for every
trace that starts with the adversary's log and continues with sound entries
that include every query of the verifier's replay. Decoding reads only
answers that verification queried. The adversary's log contains the proof's
root node, so the cut ends within the log. -/
theorem traceRecover_eq (bodyFits : E.fmt.bodyBound ≤ CanonicalPrefix.maxLength) (view : View)
    (SHA : Bytes → Digest)
    (replayed : view.verifier = (StrandAuthentication.replay E.binary E.P (E.wire) (E.earlier) E.fmt.wire
      E.bodyCodec D.execution.sample E.merkleCodec id view.original.1).run SHA)
    (sound : ∀ qa ∈ view.original.2, qa.2 = SHA qa.1)
    (cuts : ∀ key, view.cuts key = StrandCutObservation.logCut E.fmt.schema E.fmt.key key view.original.2)
    (accepted : decision view = true) (noHash : ¬hashBad view)
    (rest : List (Bytes × Digest)) (restSound : ∀ qa ∈ rest, qa.2 = SHA qa.1)
    (verified : view.verifier.2 ⊆ rest) :
    ∃ decoded, decodeView view = some decoded ∧
      traceRecover E D view.original.1 (view.original.2 ++ rest) = viewRecover E view decoded := by
  have trace := congrArg Prod.snd replayed
  have decodedEq := Protocol.Observation.decoded_of_trace E.binary E.P (E.wire) (E.earlier) E.fmt.wire
    E.bodyCodec D.execution.sample E.merkleCodec id E.hashPublic E.draw view SHA trace
  have decisionEq := Protocol.Observation.decision_of_trace E.binary E.P (E.wire) (E.earlier) E.fmt.wire
    E.bodyCodec D.execution.sample E.merkleCodec id E.hashPublic E.draw view SHA trace
  obtain ⟨decoded,found,checks⟩ := (StrandVerifier.verify_true_iff E.binary E.P (E.wire) (E.earlier)
    E.fmt.wire E.bodyCodec D.execution.sample E.hashPublic E.draw E.merkleCodec SHA id
    view.original.1).mp (decisionEq.symm.trans accepted)
  refine ⟨decoded,decodedEq.trans found,?_⟩
  have result := StrandAuthentication.replay_result E.binary E.P (E.wire) (E.earlier) E.fmt.wire
    E.bodyCodec D.execution.sample E.merkleCodec id view.original.1 SHA
  rw [← replayed] at result
  -- The trace answers every query of the verifier's replay as the oracle does.
  have traceSound : ∀ qa ∈ view.original.2 ++ rest, qa.2 = SHA qa.1 := fun qa member =>
    (List.mem_append.mp member).elim (sound qa) (restSound qa)
  have agree : ∀ qa ∈ ((StrandAuthentication.replay E.binary E.P (E.wire) (E.earlier) E.fmt.wire
      E.bodyCodec D.execution.sample E.merkleCodec id view.original.1).run SHA).2,
        traceOracle (view.original.2 ++ rest) qa.1 = qa.2 := by
    intro qa member
    rw [← trace] at member
    rw [traceOracle_eq _ SHA traceSound qa.1
      ⟨qa.2,List.mem_append_right _ (verified member)⟩]
    exact (Tree.trace_sound _ SHA qa (trace ▸ member)).symm
  have same := StrandAuthentication.decode_raw_congr E.binary E.P (E.wire) (E.earlier) E.fmt.wire
    E.bodyCodec D.execution.sample E.merkleCodec id E.hashPublic E.draw view.original.1 SHA
    (traceOracle (view.original.2 ++ rest)) agree
  -- Outside the observed exception, every ancestor of the accepted path is in the log.
  have known : ∀ raw ∈ (history ((M).input ((M).replay view.original.1 (ordinary SHA) g.roles.length))).ancestors,
      Merkle.QueryTable.Known view.original.2 raw := by
    by_contra missing
    apply noHash
    refine Or.inl ⟨?_,Or.inr ?_⟩
    · rw [result]
      exact checks.2.2.2.1
    · rw [result]
      exact missing
  have root : Merkle.QueryTable.Known view.original.2
      (history ((M).point view.original.1 (ordinary SHA) 0)).input.encode :=
    known _ (StrandRuntime.replay_node_mem E.fmt.wire E.bodyCodec (M) (E.wire).initialLink
      (fun _ => rfl) _ _ g.roles.length 0 le_rfl (Nat.zero_le _))
  have cutEq := logCut_append E.fmt.schema E.fmt.key (keyOf view.original.1) view.original.2 rest
    (history ((M).point view.original.1 (ordinary SHA) 0))
    (root_stops E bodyFits view.original.1 (ordinary SHA)) root
  unfold traceRecover viewRecover
  rw [← same,found,Option.bind_some]
  unfold Protocol.Observation.extracted logTuple
  rw [cutEq,cuts]

end LfzkV2.Standalone.Soundness.Runtime
