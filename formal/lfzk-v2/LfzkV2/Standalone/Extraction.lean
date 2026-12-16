import LfzkV2.Standalone.RuntimeSoundness
import LfzkV2.Standalone.Soundness.TraceExtraction

/-! Application soundness of the standalone proof (`Current.Mdoc.Soundness`
for one field, at one fixed setup and for any certified profile): extraction
at the original commitment cut yields a witness that the trusted circuit
accepts at the actual request's public bits.

The extractor `extract` takes no oracle. It reads the public setup, the
request and proof bytes the adversary submits, and the raw trace through
verification (`trace`): every SHA input with its answer, in order, the
adversary's queries followed by the verifier's on the submission. From the
trace it reads the commitment cut of the submitted context and, at its first
occurrence, every answer that decoding needs; it rebuilds the statement and
uniquely decodes the committed rows on the good columns
(`Soundness.Runtime.traceRecover`). Outside the hash exception it returns what
decoding the verifier's replay returns (`Soundness.Runtime.traceRecover_eq`). -/
noncomputable section
namespace LfzkV2.Standalone.Extraction
open LfzkV2.Current
open Standalone.ApplicationSetup Bcs.FiniteProbability Merkle.RandomOracle TranscriptV2
open scoped Classical

-- The frontend role lists are irrelevant here; unfolding them only slows unification.
attribute [local irreducible] LfzkV2.Current.Frontend.roles

variable {c : Standalone.CertifiedProfile} {B : Type} [Field B] [Fintype B] [DecidableEq B] [Algebra (ZMod 2) B]
variable (S : Runtime c B)
local notation "E" => S.protocol
local notation "repr" => Runtime.representations S.scalars

private instance familyLeafInhabited {k s n t : ℕ} (family : Joint.Family k s n t) : Inhabited family.Leaf :=
  ⟨fun _ => ⟨⟨fun _ _ => 0,fun _ => 0⟩,0⟩⟩

abbrev Witness := WitnessSelection.Candidate B S.binary.Original

/-- The trusted circuit accepts the request's public bits together with the
candidate's private cells. -/
def Valid (request : RuntimeSoundness.Request S) (w : Witness S) : Prop :=
  S.binary.circuit.Satisfies (ApplicationViews.inputs (RuntimeAdaptive.binaryWithBits S.binary request.publicBits)
    (ApplicationViews.binaryValues (RuntimeAdaptive.binaryWithBits S.binary request.publicBits) w))

/-- A decoded application's truth is circuit satisfaction at the actual
request: the frontend payload is reconstructed from the proof prefix. -/
theorem decoded_valid (output : S.protocol.Output) (H : S.protocol.Point → Digest × S.protocol.Answer)
    (decoded : RuntimeVerifier.Decoded S.protocol.binary S.protocol.P (S.protocol.wire))
    (found : RuntimeAdaptiveVerifier.decode S.protocol.binary S.protocol.P (S.protocol.wire) (S.protocol.earlier)
      S.protocol.hashPublic S.protocol.draw output H = some decoded)
    (w : Witness S) (truth : decoded.application.True w) : Valid S output.request w := by
  obtain ⟨_,_,valid⟩ := CanonicalRuntime.decoded_true_at_request S.protocol.binary S.protocol.P S.protocol.fmt
    (S.protocol.ideal) S.protocol.binaryCount S.protocol.metadata S.protocol.draw output H decoded found w truth
  exact valid

/-- The adversary's submitted proof output: its request and proof bytes,
parsed by the complete-proof reader. -/
def submitted (submission : RuntimeSoundness.Request S × Bytes) : S.protocol.Output :=
  ProofOutput.decode (TaggedFormat.complete repr S.g) (Defaults.proof S.g B) submission

/-- The extractor. It takes no oracle: its arguments are the public setup
and challenge reader, the request and proof bytes the adversary submits, and
a raw trace of SHA inputs and answers. -/
def extract {blocks : ℕ}
    (sample : (point : RuntimeSoundness.RoundPoint S) →
      Tree Strand.Word Digest (Option (RuntimeSoundness.RoundValue S point)) blocks)
    (submission : RuntimeSoundness.Request S × Bytes) (trace : List (Bytes × Digest)) : Option (Witness S) :=
  Soundness.Runtime.traceRecover S.protocol (Protocol.SamplerData.mk sample) (submitted S submission) trace

variable {fuel blocks Q : ℕ}
variable (body : Tree Bytes Digest (RuntimeSoundness.Request S × Bytes) fuel)
variable (fits : S.g.roles.length < 2^64)
variable (sample : (point : RuntimeSoundness.RoundPoint S) →
  Tree Strand.Word Digest (Option (RuntimeSoundness.RoundValue S point)) blocks)
local notation "D" => (Protocol.SamplerData.mk (S := E) sample : Protocol.SamplerData (E) blocks)
local notation "prog" => (Protocol.Execution.Program.mk (RuntimeSoundness.program S body) :
  Protocol.Execution.Program (Protocol.Setup.Output (E)) fuel)
local notation "Raw" => RuntimeSoundness.Raw S body fits sample
local notation "SHA" G => RuntimeSoundness.oracle S body fits sample G

/-- The raw trace through verification: the adversary's SHA queries with
their answers, in order, followed by the verifier's queries on the
submission. -/
def trace (G : Raw → Digest) : List (Bytes × Digest) :=
  (body.run (SHA G)).2 ++
    ((Soundness.Runtime.verifierReplay (E) D (submitted S (body.run (SHA G)).1)).run (SHA G)).2

/-- Actual verifier acceptance, including parsing, tuple openings and the
final seal, with the extractor, run on the adversary's submission and the
raw trace through verification, failing to produce a witness valid at the
submitted request. -/
def event (G : Raw → Digest) : Prop :=
  (ProofOutput.read (TaggedFormat.complete repr S.g) (body.run (SHA G)).1.2).isSome ∧
  Soundness.Runtime.verify S.protocol D (SHA G) (submitted S (body.run (SHA G)).1) = true ∧
  ¬ ∃ w, extract S sample (body.run (SHA G)).1 (trace S body fits sample G) = some w ∧
    Valid S (body.run (SHA G)).1.1 w

variable (bodyFits : S.fmt.bodyBound ≤ CanonicalPrefix.maxLength)

include bodyFits in
/-- Outside the hash exception, the extractor run on the raw trace through
verification returns what transcript-assisted decoding of the verifier's
replay returns, so its failure is the replay's extraction failure; with the
hash exception the failure is already counted. -/
theorem event_implies_failure (G : Raw → Digest) (bad : event S body fits sample G) :
    RuntimeSoundness.event S body fits sample G := by
  let view := Soundness.Runtime.rawObservation (E) fits D prog G
  have original := Soundness.Runtime.rawObservation_original (E) fits D prog G
  have output : view.original.1 = submitted S (body.run (SHA G)).1 := by
    have h := congrArg Prod.fst original
    simp only [RuntimeSoundness.program,Tree.run_map] at h
    exact h
  have trace : view.original.2 = (body.run (SHA G)).2 := by
    have h := congrArg Prod.snd original
    simp only [RuntimeSoundness.program,Tree.run_map] at h
    exact h
  have replayed : view.verifier =
      (Soundness.Runtime.verifierReplay (E) D view.original.1).run (SHA G) := by
    rw [Soundness.Runtime.rawObservation_verifier (E) fits D prog G, original]
    rfl
  have decision := Protocol.Observation.decision_of_trace S.protocol.binary S.protocol.P (S.protocol.wire)
    (S.protocol.earlier) S.protocol.fmt.wire S.protocol.bodyCodec (D).execution.sample S.protocol.merkleCodec id
    S.protocol.hashPublic S.protocol.draw view (SHA G) (congrArg Prod.snd replayed)
  have decodedEq := Protocol.Observation.decoded_of_trace S.protocol.binary S.protocol.P (S.protocol.wire)
    (S.protocol.earlier) S.protocol.fmt.wire S.protocol.bodyCodec (D).execution.sample S.protocol.merkleCodec id
    S.protocol.hashPublic S.protocol.draw view (SHA G) (congrArg Prod.snd replayed)
  have accepted : Protocol.Observation.decision S.protocol.binary S.protocol.P (S.protocol.wire)
      (S.protocol.earlier) S.protocol.fmt.wire S.protocol.bodyCodec (D).execution.sample S.protocol.merkleCodec id
      S.protocol.hashPublic S.protocol.draw view = true := by
    rw [decision,output]
    exact bad.2.1
  refine ⟨bad.1,accepted,or_iff_not_imp_right.mpr fun noHash => ?_⟩
  have sound : ∀ qa ∈ view.original.2, qa.2 = (SHA G) qa.1 := by
    rw [trace]
    intro qa member
    exact Tree.trace_sound body (SHA G) qa member
  have cuts : ∀ key, view.cuts key =
      StrandCutObservation.logCut S.protocol.fmt.schema S.protocol.fmt.key key view.original.2 := fun key =>
    Soundness.OracleTransport.viewMap_cuts _ _ _ _ _ _ _ _ _ _ _ _ key
  obtain ⟨decoded,found,same⟩ := Soundness.Runtime.traceRecover_eq (E) D bodyFits view (SHA G) replayed
    sound cuts accepted noHash ((Soundness.Runtime.verifierReplay (E) D view.original.1).run (SHA G)).2
    (Tree.trace_sound _ (SHA G))
    (fun qa member => by rw [replayed] at member; exact member)
  refine ⟨decoded,found,?_⟩
  rintro ⟨w,extracted,truth⟩
  apply bad.2.2
  have valid := decoded_valid S view.original.1 _ decoded (decodedEq.symm.trans found) w truth
  rw [output] at valid
  refine ⟨w,?_,valid⟩
  change Soundness.Runtime.traceRecover (E) D (submitted S (body.run (SHA G)).1)
    ((body.run (SHA G)).2 ++
      ((Soundness.Runtime.verifierReplay (E) D (submitted S (body.run (SHA G)).1)).run (SHA G)).2) = some w
  rw [← output,← trace,same]
  exact extracted

variable (fiber : RuntimeSoundness.RoundPoint S → ℕ)
variable (uniform : ∀ point value,
  (Finset.univ.filter fun stream => ((sample point).run stream).1 = some value).card = fiber point)
variable (queries : ∀ oracle : Bytes → Digest, (seen body oracle).card ≤ Q)

include bodyFits uniform queries in
/-- The standalone soundness endpoint at one setup, for every query budget
and every certified profile: the probability that the verifier accepts the
adversary's submission while the oracle-free extractor fails to return a
witness valid at the submitted request is at most `2Q/(q-1)` plus the hash
correction. -/
theorem ratio_le :
    density (event S body fits sample) ≤
      RuntimeSoundness.rate*Q + Soundness.Recovery.hashCorrection Q S.g.roles.length c.n :=
  (density_mono (fun G bad => event_implies_failure S body fits sample bodyFits G bad)).trans
    (RuntimeSoundness.linear_ratio_le S body fits sample bodyFits fiber uniform queries)

end LfzkV2.Standalone.Extraction
