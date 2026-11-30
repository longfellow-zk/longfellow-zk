import LfzkV2.Current.FrontendBodyVerifier
import LfzkV2.Standalone.FrontendBody
import LfzkV2.Standalone.FrontendPrefix

/-! Body-facing frontend reconstruction for the standalone protocol
(`Current.FrontendBodyVerifier` for one field). Successful parsing creates the
frontend, its compiled affine constraints and its replay together; the zero
totalization (`Current.FrontendBody.zeroPayload`) is used only outside
successful branches. -/
noncomputable section
namespace LfzkV2.Standalone
open LfzkV2.Current SumcheckV2

namespace FrontendBody
variable {F E Authentication : Type} [Zero F] {g : Standalone.Geometry}

/-- The complete-proof message reader is fixed to the actual body. An
unsuccessful shape decode is totalized only for the encoder and local
analysis; `PackedSetup.prepareBody` below rejects that branch. -/
def payloadOfBody {out input : ℕ} (field : E → F) (circuit : Layered.Circuit F out input)
    (proof : Replay.Output g E Authentication) : Layered.Replay.Payload circuit :=
  (ofBody circuit proof.body field).getD (Current.FrontendBody.zeroPayload circuit)

theorem payloadOfBody_of_some {out input : ℕ} (field : E → F)
    (circuit : Layered.Circuit F out input) (proof : Replay.Output g E Authentication)
    (payload : Layered.Replay.Payload circuit)
    (h : ofBody circuit proof.body field = some payload) :
    payloadOfBody field circuit proof = payload := by
  simp only [payloadOfBody,h,Option.getD_some]

end FrontendBody

namespace PackedSetup
variable {B I J Slot Pad C : Type} [Field B] [Fintype B]
  [Algebra (ZMod 2) B] [Fintype I] [DecidableEq I] [Fintype J]
variable (setup : FrontendVerifier.PackedSetup B I J Slot Pad)
variable {g : Standalone.Geometry} {E Authentication : Type}

/-- The packed frontend receives only its actual proof messages. Packing
response values remain separate protocol data. -/
def prepareBody (body : Body g E Authentication) (field : E → B)
    (decode : C → ℕ → B) (nonzero : C → Linear.TerminalSampling.Nonzero B)
    (answers : ℕ → C) (U delta : I → B) (A : B) :
    Option (Σ prepared : Frontend.Packed B I J Slot Pad,
      Application.Replay prepared.circuit prepared.messages C) :=
  (FrontendBody.ofBody setup.circuit body field).map fun payload =>
    ⟨setup.prepare payload decode nonzero answers U delta A,
      setup.replay payload decode nonzero answers U delta A⟩

theorem prepareBody_decoded (body : Body g E Authentication) (field : E → B)
    (decode : C → ℕ → B) (nonzero : C → Linear.TerminalSampling.Nonzero B)
    (answers : ℕ → C) (U delta : I → B) (A : B)
    (result : Σ prepared : Frontend.Packed B I J Slot Pad,
      Application.Replay prepared.circuit prepared.messages C)
    (h : prepareBody setup body field decode nonzero answers U delta A = some result) :
    ∃ payload, FrontendBody.ofBody setup.circuit body field = some payload ∧
      result = ⟨setup.prepare payload decode nonzero answers U delta A,
        setup.replay payload decode nonzero answers U delta A⟩ := by
  obtain ⟨payload,hpayload,he⟩ := Option.map_eq_some_iff.mp h
  exact ⟨payload,hpayload,he.symm⟩

theorem prepareBody_exists_iff_shape (body : Body g E Authentication)
    (field : E → B) (decode : C → ℕ → B)
    (nonzero : C → Linear.TerminalSampling.Nonzero B) (answers : ℕ → C)
    (U delta : I → B) (A : B) :
    (∃ result, prepareBody setup body field decode nonzero answers U delta A = some result) ↔
      g.binary.stages.map Stage.rounds = Current.FrontendBody.widths setup.circuit := by
  constructor
  · rintro ⟨result,h⟩
    obtain ⟨payload,hpayload,_⟩ := prepareBody_decoded setup body field decode nonzero answers U delta A result h
    exact (Current.FrontendBody.decode_exists_iff_shape field setup.circuit g.binary body.binary).mp
      ⟨payload,hpayload⟩
  · intro hshape
    obtain ⟨payload,hpayload⟩ :=
      (Current.FrontendBody.decode_exists_iff_shape field setup.circuit g.binary body.binary).mpr hshape
    exact ⟨⟨setup.prepare payload decode nonzero answers U delta A,
      setup.replay payload decode nonzero answers U delta A⟩,
      by simp only [prepareBody,FrontendBody.ofBody,hpayload,Option.map_some]⟩

end PackedSetup

namespace FrontendBody
variable {g : Standalone.Geometry} {E Authentication Key Base C F : Type} [Field F]
variable {out input : ℕ}

/-- The typed frontend getter reconstructs the messages bound from the
actual body. The caller supplies public window bounds only. -/
theorem prefix_message
    (e : Replay.Encoding g E Authentication Key (Base × Layered.Replay.Message F) C)
    (field : E → F) (circuit : Layered.Circuit F out input) (start : ℕ)
    (initialLink : Digest) (proof : Replay.Output g E Authentication)
    (H : Replay.Point g E Authentication Key (Base × Layered.Replay.Message F) → Digest × C)
    (n : ℕ) (hn : n ≤ g.roles.length) (hfit : start+FrontendReplay.slots circuit ≤ g.roles.length)
    (role : Layered.Replay.LayerRole circuit)
    (hbound : start+FrontendReplay.queryIndex circuit role 0 ≤ n) :
    Layered.Replay.layerMessage circuit
      (Replay.Encoding.frontendPayload circuit start
        (((e.withFrontend circuit (payloadOfBody field circuit) start).chain initialLink).point proof H n)) role =
      Layered.Replay.layerMessage circuit (payloadOfBody field circuit proof) role :=
  e.withFrontend_message circuit (payloadOfBody field circuit) start initialLink proof H n hn hfit role hbound

/-- Successful shape decoding removes the zero totalization entirely. -/
theorem prefix_message_of_some
    (e : Replay.Encoding g E Authentication Key (Base × Layered.Replay.Message F) C)
    (field : E → F) (circuit : Layered.Circuit F out input) (start : ℕ)
    (initialLink : Digest) (proof : Replay.Output g E Authentication)
    (H : Replay.Point g E Authentication Key (Base × Layered.Replay.Message F) → Digest × C)
    (payload : Layered.Replay.Payload circuit)
    (hdecoded : ofBody circuit proof.body field = some payload)
    (n : ℕ) (hn : n ≤ g.roles.length) (hfit : start+FrontendReplay.slots circuit ≤ g.roles.length)
    (role : Layered.Replay.LayerRole circuit)
    (hbound : start+FrontendReplay.queryIndex circuit role 0 ≤ n) :
    Layered.Replay.layerMessage circuit
      (Replay.Encoding.frontendPayload circuit start
        (((e.withFrontend circuit (payloadOfBody field circuit) start).chain initialLink).point proof H n)) role =
      Layered.Replay.layerMessage circuit payload role :=
  (prefix_message e field circuit start initialLink proof H n hn hfit role hbound).trans
    (congrArg (fun p => Layered.Replay.layerMessage circuit p role)
      (payloadOfBody_of_some field circuit proof payload hdecoded))

end FrontendBody
end LfzkV2.Standalone
