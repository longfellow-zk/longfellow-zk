import LfzkV2.Standalone.Runtime
import LfzkV2.Standalone.CanonicalRequest
import LfzkV2.Standalone.Soundness.Composition
import LfzkV2.Standalone.ProofOutput
import Bcs.ProbabilityBounds

/-! Specialize the standalone strand verifier to a concrete runtime
(`Current.Mdoc.RuntimeSoundness` for one field, for any certified profile).
The adversary submits arbitrary proof bytes. The complete-proof parser is a
pure output map, so malformed proofs are rejected without spending an oracle
query or changing the original query count.

For every certified profile the certificate's parent budget is at most the
ordinary rate `2/(q-1)`, so the leading linear bound needs no further
profile-specific constant. -/
noncomputable section
namespace LfzkV2.Standalone.RuntimeSoundness
open LfzkV2.Current
open Bcs.FiniteProbability Merkle.RandomOracle TranscriptV2
open scoped Classical

-- The frontend role lists are irrelevant here; unfolding them only slows unification.
attribute [local irreducible] LfzkV2.Current.Frontend.roles

variable {c : Standalone.CertifiedProfile} {B : Type} [Field B] [Fintype B] [DecidableEq B] [Algebra (ZMod 2) B]
variable (S : Runtime c B)
local notation "E" => S.protocol
local notation "repr" => Runtime.representations S.scalars

/-- The ordinary per-query rate of every protocol boundary. -/
def rate : ℚ := 2/((Adapter.Mdoc.binaryOrder-1:ℕ):ℚ)

theorem columns_pos (c : Standalone.CertifiedProfile) : 0 < c.n := by
  have := ConcreteSetup.columns_bound (c := c)
  have := c.positive_degree
  omega

instance saltInhabited (c : Standalone.CertifiedProfile) : Inhabited (Fin c.n × MerkleNonce) :=
  ⟨⟨⟨0,columns_pos c⟩,fun _ => 0⟩⟩

private instance familyLeafInhabited {k s n t : ℕ} (family : Joint.Family k s n t) : Inhabited family.Leaf :=
  ⟨fun _ => ⟨⟨fun _ _ => 0,fun _ => 0⟩,0⟩⟩

def fallbackPath :
    StrandMerkleMissingQueries.SelectedPath (n := c.n) (Salt := Fin c.n × MerkleNonce)
      (M := (Joint.Single.family S.protocol.First).Leaf) (D := Digest) (Enc := Bytes) where
  I := {⟨0,columns_pos c⟩}
  a := fun _ => default
  pf := ⟨fun column => (column.val,fun _ => 0),fun _ => 0⟩
  root := 0
  column := ⟨0,columns_pos c⟩
  opened := Finset.mem_singleton_self _
  cut := []

abbrev Request := CanonicalRequest.Request S.binary.nPublic
abbrev RoundPoint := S.fmt.Point
abbrev RoundValue (point : RoundPoint S) := S.protocol.RoleValue point

variable {fuel blocks Q : ℕ}
variable (body : Tree Bytes Digest (Request S × Bytes) fuel)
variable (fits : S.g.roles.length < 2^64)
variable (sample : (point : RoundPoint S) →
  Tree Strand.Word Digest (Option (RoundValue S point)) blocks)

local notation "D" => (Protocol.SamplerData.mk (S := E) sample : Protocol.SamplerData (E) blocks)

def program := body.map (ProofOutput.decode (TaggedFormat.complete repr S.g) (Defaults.proof S.g B))

local notation "prog" => (Protocol.Execution.Program.mk (program S body) :
  Protocol.Execution.Program (Protocol.Setup.Output (E)) fuel)

abbrev Raw := Soundness.Runtime.Raw E fits D prog

local notation "rawSHA" => Soundness.Runtime.rawOracle E fits D prog
local notation "failure" => Soundness.Runtime.rawFailure E fits D prog

def oracle (G : Raw S body fits sample → Digest) : Bytes → Digest := rawSHA G

/-- Successful parsing of the submitted complete proof, then the actual
verifier's acceptance with the transcript-assisted extraction failing. -/
def event (G : Raw S body fits sample → Digest) : Prop :=
  (ProofOutput.read (TaggedFormat.complete repr S.g) (body.run (rawSHA G)).1.2).isSome ∧ failure G

variable (bodyFits : S.fmt.bodyBound ≤ CanonicalPrefix.maxLength)
variable (fiber : RoundPoint S → ℕ)
variable (uniform : ∀ point value,
  (Finset.univ.filter fun stream => ((sample point).run stream).1 = some value).card = fiber point)
local notation "L" => (Protocol.SamplerLaws.mk (data := D) fiber uniform : Protocol.SamplerLaws (D))
local notation "inputs" => (Soundness.Inputs.mk (protocol := E)
  (ConcreteSetup.addresses S.openings_lt S.binary S.nodes)
  (ConcreteSetup.addresses_eq S.openings_lt S.binary S.nodes) bodyFits : Soundness.Inputs (E))
local notation "setup" => (Soundness.Setup.mk (E) inputs fits (fallbackPath S)
  (Runtime.metadata_setupOnly S.openings_lt S.binary S.plan S.scalars S.privateFits S.degreeFits
    S.responseFits S.productFits S.setup) (by intros; rfl) : Soundness.Setup c S.g B B)
variable (queries : ∀ SHA : Bytes → Digest, (seen body SHA).card ≤ Q)

omit [DecidableEq B] in
private theorem guess_fits (budget : Q < 2^127) : (2*Q : ℚ)/2^256 ≤ rate := by
  have hQ : (Q : ℚ) ≤ 2^127 := by exact_mod_cast budget.le
  unfold rate
  norm_num [Adapter.Mdoc.binaryOrder]
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith

include bodyFits uniform queries in
/-- Leading linear soundness of the standalone verifier, for every query
budget and every certified profile. -/
theorem linear_ratio_le :
    density (event S body fits sample) ≤
      rate*Q + Soundness.Recovery.hashCorrection Q S.g.roles.length c.n := by
  apply query_bound_or_one Q (2^127) (density_le_one (event S body fits sample))
  · intro budget
    have support (SHA : Bytes → Digest) : (seen (program S body) SHA).card ≤ Q := by
      simpa only [program,seen,Bcs.TotalOracle.queried,Tree.run_map] using queries SHA
    have bound := Soundness.Composition.soundness_linear setup (Protocol.Sampler.mk D L)
      (Protocol.Execution.Adversary.mk prog support) rate (by unfold rate; positivity) le_rfl
      c.parent_budget_le (guess_fits budget)
    exact (density_mono (q := failure) (fun _ valid => valid.2)).trans bound
  · intro bounded
    have castBound : (2^127 : ℚ) ≤ Q := by exact_mod_cast bounded
    have atCutoff : (1 : ℚ) ≤ rate*(2^127 : ℚ) := by
      norm_num [rate, Adapter.Mdoc.binaryOrder]
    have leading := mul_le_mul_of_nonneg_left castBound (by unfold rate; positivity : (0 : ℚ) ≤ rate)
    have correction : 0 ≤ Soundness.Recovery.hashCorrection Q S.g.roles.length c.n := by
      unfold Soundness.Recovery.hashCorrection
      positivity
    linarith

end LfzkV2.Standalone.RuntimeSoundness
