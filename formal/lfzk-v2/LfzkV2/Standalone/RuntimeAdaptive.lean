import LfzkV2.Standalone.RuntimeSource
import LfzkV2.Standalone.ApplicationViewReplay

/-! Adaptive public values with fixed circuit topology, for the standalone
protocol (`Current.RuntimeAdaptive` for one field). Early query contexts
contain only data already bound at that point; the public bits are read from
the statement context. -/
noncomputable section
namespace LfzkV2.Standalone.RuntimeAdaptive
open LfzkV2.Current
open Standalone.Application Standalone.ApplicationSetup Standalone.ApplicationViews Standalone.ApplicationOracle RecursivePolygero SumcheckV2
open scoped Classical

section FamilyReplay
variable {g : Standalone.Geometry} {F' : Type} {Auth Key Block C Request : Type}

/-- The adversary may choose its public request together with its proof.
Only the encoding of that chosen request determines the actual replay. -/
structure Output where
  request : Request
  proof : Replay.Output g F' Auth

instance [Fintype Request] [Fintype (Replay.Output g F' Auth)] :
    Fintype (Output (g := g) (F' := F') (Auth := Auth) (Request := Request)) := by
  apply Fintype.ofInjective (fun output => (output.request,output.proof))
  intro first second h
  cases first
  cases second
  cases h
  rfl

variable (encodings : Request → Replay.Encoding g F' Auth Key Block C)
variable (initialLink : Digest)

/-- A family shares one query domain and one public topology. Public data
is written at the same boundaries as in the selected member's runtime. -/
def chain : TranscriptV2.Chain (Replay.Point g F' Auth Key Block) Digest C
    (Output (g := g) (F' := F') (Auth := Auth) (Request := Request))
    g.roles.length where
  parent := Input.parent
  claimed := Input.claimed initialLink
  State := Replay.State g F' Auth Key Block C
  rank := Input.rank
  initial output := (encodings output.request).initial output.proof
  input := Replay.State.point
  advance output _ state answer := (encodings output.request).advance output.proof state answer
  initial_rank output := (encodings output.request).stateAt_rank output.proof 0 (Nat.zero_le _)
    ((encodings output.request).context output.proof) Fin.elim0
  advance_rank output := (encodings output.request).advance_rank output.proof
  advance_parent output := (encodings output.request).advance_parent output.proof
  advance_link output i state answer h :=
    (encodings output.request).advance_link output.proof i state answer h initialLink
  finalSeal output := output.proof.finalSeal

/-- Selecting a member is not a union bound. This identity merely locates
its actual path in the one common-domain adaptive experiment. -/
theorem replay_eq (output : Output (g := g) (F' := F')
    (Auth := Auth) (Request := Request))
    (H : Replay.Point g F' Auth Key Block → Digest × C) (n : ℕ) :
    (chain encodings initialLink).replay output H n =
      ((encodings output.request).chain initialLink).replay output.proof H n := by
  induction n with
  | zero => rfl
  | succ n ih =>
      simp only [TranscriptV2.Chain.replay]
      split_ifs
      · rw [ih]
        rfl
      · exact ih

theorem point_eq (output : Output (g := g) (F' := F')
    (Auth := Auth) (Request := Request))
    (H : Replay.Point g F' Auth Key Block → Digest × C) (n : ℕ) :
    (chain encodings initialLink).point output H n =
      ((encodings output.request).chain initialLink).point output.proof H n := by
  exact congrArg Replay.State.point (replay_eq encodings initialLink output H n)

end FamilyReplay

section PublicValues
variable {B : Type} [Field B] [Fintype B] [DecidableEq B] [Algebra (ZMod 2) B]

def binaryWithBits (binary : BinaryPublic B) (bits : Fin binary.nPublic → Bool) : BinaryPublic B :=
  { binary with publicBits := bits }

omit [Fintype B] [DecidableEq B] in
@[simp] theorem binaryWithBits_cells (binary : BinaryPublic B) (bits : Fin binary.nPublic → Bool) :
    (binaryWithBits binary bits).cells = binary.cells := rfl

end PublicValues

section ApplicationReader
open Current.Application (FieldBackend FieldBackend.participant FieldBackend.indexed)
variable {g : Standalone.Geometry} {F' Base Key C B Salt : Type}
variable [Field B] [Fintype B] [DecidableEq B] [Algebra (ZMod 2) B] [Fintype C]
variable {k s n t : ℕ}
variable (binary : BinaryPublic B) (P : FieldBackend B k s n t)
variable (cfg : RuntimeVerifier.Public (g := g) binary P (F' := F')
  (Base := Base) (Key := Key) (C := C) (Salt := Salt))
variable (hashPublic : Key → Option (Fin binary.nPublic → Bool))
local notation "Point" => RuntimeVerifier.Point (g := g) (F' := F') (Base := Base) (Key := Key)
local notation "System" => RuntimeVerifier.System binary (C := C)
local notation "First" => RuntimeVerifier.first binary P cfg

/-- The public vector is obtained from bound data. The application compiler
remains the concrete checked constructor used by the fixed reader. -/
def application (point : Point) (past : Fin point.rank → C) : Option System := do
  let bits ← hashPublic point.context
  ApplicationPrefix.decodeChecked (binaryWithBits binary bits) cfg.packingDegree cfg.binaryField
    cfg.binaryDecode cfg.binaryNonzero cfg.fallback point past

omit [Fintype C] in
/-- Successful adaptive reconstruction exposes the actual parsed public
values and the same checked frontend constructor; it is not a certificate. -/
theorem application_spec (point : Point) (past : Fin point.rank → C) (A : System)
    (h : application binary P cfg hashPublic point past = some A) :
    ∃ (bits : Fin binary.nPublic → Bool), hashPublic point.context = some bits ∧
      ApplicationPrefix.decodeChecked (binaryWithBits binary bits) cfg.packingDegree cfg.binaryField
        cfg.binaryDecode cfg.binaryNonzero cfg.fallback point past = some A := by
  simp only [application,Option.bind_eq_bind,Option.bind_eq_some_iff] at h
  exact h

/-- The one adaptive backend statement depends only on its bound preimage and
strict earlier answers. Its physical map and equation order are constructed
by the same numerical checks as the fixed runtime decoder. -/
def statementAt (point : Point) (past : Fin point.rank → C) :
    Option (Σ A : System, Application.StatementData A First) := do
  let A ← application binary P cfg hashPublic point past
  let layout ← StatementCompiler.addresses P binary.cells
  let fingerprint ← ApplicationPrefix.strictAnswer point past 0
  let targets ← point.readAt g.binaryStart (fun block => block.2.fingerprints)
  let data ← StatementCompiler.compile P A layout cfg.countBinary
    (cfg.fingerprintBinary fingerprint) (cfg.binaryField targets.1,cfg.binaryField targets.2)
  pure ⟨A,data⟩

end ApplicationReader
end LfzkV2.Standalone.RuntimeAdaptive
