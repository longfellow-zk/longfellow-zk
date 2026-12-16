import LfzkV2.Standalone.ZeroKnowledge.CompleteFrontend
import LfzkV2.Standalone.RuntimeAdaptive

/-! Public requests choose public circuit values, not circuit topology
(`Current.ZeroKnowledge.RequestedSimulator` for one field). This constructor
installs the chosen public bits before running the frontend. No semantic
correspondence assumption is needed to connect those values to the request
packets: geometry, format, backend and challenge readers are unchanged. -/
noncomputable section
namespace LfzkV2.Standalone
open LfzkV2.Current LfzkV2.Current.ZeroKnowledge
open scoped Classical

variable {c : Standalone.CertifiedProfile} {B : Type} [Field B] [Fintype B] [DecidableEq B] [Algebra (ZMod 2) B]

/-- The runtime with the request's public bits in the trusted circuit's
public inputs. -/
def Runtime.withBits (S : Runtime c B) (bits : Fin S.binary.nPublic → Bool) : Runtime c B :=
  { S with binary := RuntimeAdaptive.binaryWithBits S.binary bits, plan := S.plan }

namespace ZeroKnowledge.RequestedSimulator
open ZeroKnowledge.Frontend
variable (S : Runtime c B) (bits : Fin S.binary.nPublic → Bool)

theorem withBits_binary : (S.withBits bits).binary = RuntimeAdaptive.binaryWithBits S.binary bits := rfl

def privateFrontendEquiv : CompleteHonest.Tape S ≃ CompleteHonest.Tape (S.withBits bits) where
  toFun coins := ⟨coins.binary,coins.packing⟩
  invFun coins := ⟨coins.binary,coins.packing⟩
  left_inv _ := rfl
  right_inv _ := rfl

def publicFrontendEquiv : CompleteSimulation.Coins S ≃ CompleteSimulation.Coins (S.withBits bits) where
  toFun coins := ⟨coins.fingerprints,coins.binary,coins.packing⟩
  invFun coins := ⟨coins.fingerprints,coins.binary,coins.packing⟩
  left_inv _ := rfl
  right_inv _ := rfl

end ZeroKnowledge.RequestedSimulator
end LfzkV2.Standalone
