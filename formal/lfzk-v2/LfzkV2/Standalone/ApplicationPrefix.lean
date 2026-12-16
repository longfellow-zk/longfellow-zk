import LfzkV2.Current.ApplicationPrefix
import LfzkV2.Standalone.ApplicationSetup
import LfzkV2.Standalone.FrontendBodyVerifier
import LfzkV2.Standalone.ProtocolWrites
import LfzkV2.Standalone.BackendPositions

/-! Application reconstruction from bound messages and strict prior answers
(`Current.ApplicationPrefix` for one field). Missing or malformed prover
fields are rejected; a successful branch supplies its frontend payload to the
ordinary compiler. The message readers (`Current.ApplicationPrefix.Messages`)
and `mapMessage` are reused. -/
noncomputable section
namespace LfzkV2.Standalone.ApplicationPrefix
open LfzkV2.Current SumcheckV2 Standalone.ApplicationSetup
open Current.ApplicationPrefix (mapMessage)

variable {g : Standalone.Geometry} {F' Auth Key Base C B : Type}
variable [Field B] [Fintype B] [DecidableEq B] [Algebra (ZMod 2) B]

local notation "Point" => Input g.roles Key (Base × ProtocolWrites.Fresh g F') Digest
  (Body g F' Auth)

/-- A message is obtained only from the recorded block at its actual
frontend position; an unavailable block remains missing. -/
def wire {F : Type} (point : Point) (field : F' → F) (start q : ℕ) :
    Option (Layered.Replay.Message F) :=
  point.readAt (start+q) (fun block => some (mapMessage field block.2.frontend))

def strictAnswer (point : Point) (past : Fin point.rank → C) (q : ℕ) : Option C :=
  if h : q < point.rank then some (past ⟨q,h⟩) else none

def answerTape (point : Point) (past : Fin point.rank → C) (fallback : C) (start q : ℕ) : C :=
  (strictAnswer point past (start+q)).getD fallback

theorem answerTape_eq (point : Point) (past : Fin point.rank → C) (fallback : C)
    (start q : ℕ) (h : start+q < point.rank) :
    answerTape point past fallback start q = past ⟨start+q,h⟩ := by
  simp only [answerTape,strictAnswer,dif_pos h,Option.getD_some]

/-- Retain only the frontend's answer window, so that the completed frontend
is identical at later prefixes. -/
def frontendTape (point : Point) (past : Fin point.rank → C) (fallback : C)
    (start slots q : ℕ) : C :=
  if q < slots then answerTape point past fallback start q else fallback

theorem read_frontendTape {F Pad : Type} [Field F] {out input : ℕ}
    (circuit : Layered.Circuit F out input) (plan : Layered.Replay.PadPlan (Pad := Pad) circuit)
    (payload : Layered.Replay.Payload circuit) (decode : C → ℕ → F)
    (nonzero : C → Linear.TerminalSampling.Nonzero F)
    (point : Point) (past : Fin point.rank → C) (fallback : C) (start : ℕ) :
    FrontendReplay.read decode nonzero circuit plan payload
        (frontendTape point past fallback start (FrontendReplay.slots circuit)) =
      FrontendReplay.read decode nonzero circuit plan payload (answerTape point past fallback start) := by
  apply FrontendReplay.readFrom_eq_of_prefix
  intro q hq
  have hq' : q < FrontendReplay.slots circuit := by simpa only [Nat.zero_add] using hq
  simp only [frontendTape,if_pos hq']

def packingIndex (g : Standalone.Geometry) : ℕ := g.binaryStart+(g.binary.roles .binary).length

/-- Read the frontend's parsed data from the bound message window, the
packing writes and the strict prior answers. -/
def readBinary (s : BinaryPublic B) (hdegree : g.packingDegree = s.degree) (field : F' → B)
    (decode : C → ℕ → B) (nonzero : C → Linear.TerminalSampling.Nonzero B)
    (fallback : C) (point : Point) (past : Fin point.rank → C) : Option (BinaryData s C) := do
  let U ← point.readAt (packingIndex g) (fun block => block.2.packingU)
  let packing ← strictAnswer point past (packingIndex g)
  let A ← point.readAt g.batchingIndex.val (fun block => block.2.packingA.map field)
  if g.binaryStart+FrontendReplay.slots s.circuit ≤ point.rank then
    let payload ← Current.ApplicationPrefix.Messages.read s.circuit (wire point field g.binaryStart)
    some {
      payload := payload
      decode := decode
      nonzero := nonzero
      answers := frontendTape point past fallback g.binaryStart (FrontendReplay.slots s.circuit)
      U := fun i => field (U (Fin.cast hdegree.symm i))
      delta := fun i => decode packing i.val
      A := A }
  else none

/-- The runtime application decoder: message and challenge parsing precede
the packing trace check. Rejected branches stay `none`. -/
def decodeChecked (s : BinaryPublic B) (hdegree : g.packingDegree = s.degree) (field : F' → B)
    (decode : C → ℕ → B) (nonzero : C → Linear.TerminalSampling.Nonzero B)
    (fallback : C) (point : Point) (past : Fin point.rank → C) := do
  let binary ← readBinary s hdegree field decode nonzero fallback point past
  ApplicationSetup.decode s binary

omit [Fintype B] [DecidableEq B] in
theorem readBinary_spec (s : BinaryPublic B) (hdegree : g.packingDegree = s.degree) (field : F' → B)
    (decode : C → ℕ → B) (nonzero : C → Linear.TerminalSampling.Nonzero B)
    (fallback : C) (point : Point) (past : Fin point.rank → C) (data : BinaryData s C)
    (h : readBinary s hdegree field decode nonzero fallback point past = some data) :
    g.binaryStart+FrontendReplay.slots s.circuit ≤ point.rank ∧
      (∃ U, point.readAt (packingIndex g) (fun block => block.2.packingU) = some U ∧
        data.U = fun i => field (U (Fin.cast hdegree.symm i))) ∧
      (∃ packing, strictAnswer point past (packingIndex g) = some packing ∧
        data.delta = fun i => decode packing i.val) ∧
      point.readAt g.batchingIndex.val (fun block => block.2.packingA.map field) = some data.A ∧
      Current.ApplicationPrefix.Messages.read s.circuit (wire point field g.binaryStart) = some data.payload ∧
      data.decode = decode ∧ data.nonzero = nonzero ∧
      data.answers = frontendTape point past fallback g.binaryStart (FrontendReplay.slots s.circuit) := by
  unfold readBinary at h
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at h
  obtain ⟨U,hU,packing,hpacking,A,hA,h⟩ := h
  split at h
  · rename_i hslots
    simp only [Option.bind_eq_some_iff] at h
    obtain ⟨payload,hpayload,hresult⟩ := h
    cases Option.some.inj hresult
    exact ⟨hslots,⟨U,hU,rfl⟩,⟨packing,hpacking,rfl⟩,hA,hpayload,rfl,rfl,rfl⟩
  · contradiction

/-- Successful decoding exposes the parsed frontend record and the actual
trace check; these are conclusions of the reader, not premises. -/
theorem decodeChecked_spec (s : BinaryPublic B) (hdegree : g.packingDegree = s.degree) (field : F' → B)
    (decode : C → ℕ → B) (nonzero : C → Linear.TerminalSampling.Nonzero B)
    (fallback : C) (point : Point) (past : Fin point.rank → C) (system)
    (h : decodeChecked s hdegree field decode nonzero fallback point past = some system) :
    ∃ binary, readBinary s hdegree field decode nonzero fallback point past = some binary ∧
      ApplicationSetup.decode s binary = some system := by
  simp only [decodeChecked,Option.bind_eq_bind,Option.bind_eq_some_iff] at h
  exact h

end LfzkV2.Standalone.ApplicationPrefix
