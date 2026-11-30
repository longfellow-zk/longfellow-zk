import LfzkV2.Standalone.StrandSealIndependence
import Merkle.QueryTable

/-! Recover an opening reader from the submitted proof and original query
table. Replaying recorded node answers makes no fresh hash queries. Once
the missing-node event is excluded, it gives the actual verifier's point
and digest, even if the prover queried those nodes out of protocol order.
Only the reader then consults the oracle, exclusively in the PRF domain. -/
namespace LfzkV2.Standalone.StrandRecordedReplay
open LfzkV2.Current
open Current.Application (FieldBackend FieldBackend.participant FieldBackend.indexed)
open CanonicalPrefix QueryRuntime TranscriptV2 Merkle.RandomOracle

abbrev Trace := List (Bytes × Digest)

def recorded (trace : Trace) : Strand.Oracle :=
  fun raw => (Merkle.QueryTable.answer trace raw).getD (fun _ => 0)

theorem recorded_eq (trace : Trace) (H : Strand.Oracle)
    (sound : ∀ entry ∈ trace, H entry.1 = entry.2) (raw : Bytes)
    (known : ∃ digest, (raw,digest) ∈ trace) : recorded trace raw = H raw := by
  unfold recorded
  rw [Merkle.QueryTable.answer_of_mem trace H sound raw known]
  rfl

section Replay
variable {g : Standalone.Geometry} {F' : Type} {Auth Key Fresh C : Type}
variable {capacity blocks : ℕ}
variable (wire : NodeWire) (bodyCodec : WholeCodec (Body g F' Auth))
variable (encoding : Replay.Encoding g F' Auth Key (Block capacity Fresh) C)
variable (fallback : C) (proof : Replay.Output g F' Auth) (trace : Trace)

def point (index : ℕ) : Replay.Point g F' Auth Key (Block capacity Fresh) :=
  (encoding.transcript proof fallback).replay
    (fun current => recorded trace (StrandRuntime.history wire bodyCodec current).input.encode) index

variable (sample : Replay.Point g F' Auth Key (Block capacity Fresh) →
  Tree Strand.Word Digest (Option C) blocks)

/-- Both the reader program and its PRF key are fixed by the proof and
recorded table. Failure remains `none`; no successful sampling is assumed. -/
def read (H : Strand.Oracle) (index : ℕ) : Option C :=
  let current := point wire bodyCodec encoding fallback proof trace index
  let history := StrandRuntime.history wire bodyCodec current
  ((sample current).run (fun counter =>
    H (Strand.Input.prf history.id (recorded trace history.input.encode) counter).encode)).1

theorem read_congr (H H' : Strand.Oracle)
    (prfs : ∀ id digest counter,
      H (Strand.Input.prf id digest counter).encode =
        H' (Strand.Input.prf id digest counter).encode) (index : ℕ) :
    read wire bodyCodec encoding fallback proof trace sample H index =
      read wire bodyCodec encoding fallback proof trace sample H' index := by
  have same (id : Strand.Word) (digest : Digest) :
      (fun counter => H (Strand.Input.prf id digest counter).encode) =
        (fun counter => H' (Strand.Input.prf id digest counter).encode) := funext (prfs id digest)
  dsimp only [read]
  rw [same]

theorem read_off (H H' : Strand.Oracle) (raw : Bytes)
    (nonPrf : ∀ id digest counter, raw ≠ (Strand.Input.prf id digest counter).encode)
    (agree : Bcs.TotalOracle.AgreeOff raw H H') (index : ℕ) :
    read wire bodyCodec encoding fallback proof trace sample H index =
      read wire bodyCodec encoding fallback proof trace sample H' index := by
  apply read_congr
  intro id digest counter
  exact agree _ (Ne.symm (nonPrf id digest counter))

variable (initial : Digest)
variable (independent : ∀ i first second, encoding.block proof i first = encoding.block proof i second)
local notation "oracle" => TranscriptV2.StrandVerifier.oracle (StrandRuntime.history wire bodyCodec) sample fallback

include independent in
theorem point_eq (H : Strand.Oracle) (index : ℕ)
    (sound : ∀ entry ∈ trace, H entry.1 = entry.2)
    (known : ∀ i < index, ∃ digest,
      ((StrandRuntime.history wire bodyCodec ((encoding.chain initial).point proof (oracle H) i)).input.encode,digest) ∈ trace) :
    (encoding.chain initial).point proof (oracle H) index = point wire bodyCodec encoding fallback proof trace index := by
  rw [encoding.replay_transcript proof fallback independent]
  apply Replay.Transcript.replay_congr_on_prefix
  intro i earlier
  rw [← encoding.replay_transcript proof fallback independent initial (oracle H) i]
  rw [TranscriptV2.StrandVerifier.oracle_node]
  exact (recorded_eq trace H sound _ (known i earlier)).symm

include independent in
/-- The recovered reader returns the verifier's actual challenge. The
premise is exactly that its prefix and current node occur in the original
trace; it requires neither their chronological order nor distinct digests. -/
theorem read_eq (H : Strand.Oracle) (index : ℕ)
    (sound : ∀ entry ∈ trace, H entry.1 = entry.2)
    (known : ∀ i ≤ index, ∃ digest,
      ((StrandRuntime.history wire bodyCodec ((encoding.chain initial).point proof (oracle H) i)).input.encode,digest) ∈ trace) :
    (read wire bodyCodec encoding fallback proof trace sample H index).getD fallback =
      (oracle H ((encoding.chain initial).point proof (oracle H) index)).2 := by
  have same := point_eq wire bodyCodec encoding fallback proof trace sample initial independent H index
    sound (fun i earlier => known i (by omega))
  dsimp only [read]
  rw [← same,recorded_eq trace H sound _ (known index le_rfl)]
  exact (TranscriptV2.StrandVerifier.oracle_challenge _ _ _ _ _).symm

end Replay

section Runtime
open Standalone.Application Standalone.ApplicationSetup
variable {g : Standalone.Geometry} {F' : Type} {C B Salt : Type}
variable [Field B] [Fintype B] [DecidableEq B] [Algebra (ZMod 2) B]
variable {k s n t blocks : ℕ}
variable (binary : BinaryPublic B)
variable (P : FieldBackend B k s n t)
variable (fmt : Format g F' binary.nPublic)
variable (cfg : RuntimeVerifier.Public (g := g) binary P (F' := F')
  (Base := fmt.Base)
  (Key := fmt.Key) (C := C) (Salt := Salt))
variable (binaryCount : fmt.binaryPublic = binary.nPublic)
variable (metadata : fmt.RequestMetadata C)
variable (independent : fmt.ChallengeIndependent metadata)
variable (sample : fmt.Point →
  Tree Strand.Word Digest (Option C) blocks)

local notation "W" => CanonicalRuntime.wirePublic binary P fmt cfg
local notation "Earlier" => CanonicalRuntime.earlier binary P fmt cfg binaryCount metadata
local notation "M" => RuntimeAdaptiveVerifier.chain binary P (W) (Earlier)
local notation "bodyCodec" => fmt.body
local notation "oracle" => StrandVerifier.oracle binary P (W) fmt.wire bodyCodec sample

end Runtime
end LfzkV2.Standalone.StrandRecordedReplay
