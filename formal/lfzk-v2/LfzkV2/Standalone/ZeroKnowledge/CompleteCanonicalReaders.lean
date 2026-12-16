import LfzkV2.Standalone.CanonicalRequest
import LfzkV2.Standalone.CanonicalRuntime
import LfzkV2.Standalone.BackendPath
import LfzkV2.Standalone.ZeroKnowledge.CompleteFrontend

/-! Canonical public statement and batching readers
(`Current.ZeroKnowledge.CompleteCanonicalVerifier` readers for one field).
These unchanged runtime constructors are shared by completeness and the
numbered-SHA coupling; importing them does not import an opening-programming
simulator or its privacy proof. -/
noncomputable section
set_option maxRecDepth 4096
namespace LfzkV2.Standalone.ZeroKnowledge.CompleteCanonicalVerifier
open LfzkV2.Current
open scoped Classical

variable {c : Standalone.CertifiedProfile} {B : Type} [Field B] [Fintype B] [DecidableEq B] [Algebra (ZMod 2) B]
variable (S : Runtime c B)
variable (metadata : S.fmt.RequestMetadata S.protocol.Answer)

def earlier := CanonicalRuntime.earlier S.binary S.protocol.P S.fmt S.protocol.cfg rfl metadata

def encoding (request : S.fmt.Request) :=
  S.fmt.bodyEncoding (CanonicalRuntime.binaryRequest S.binary S.protocol.P S.fmt S.protocol.cfg rfl) metadata request

local notation "Cfg" => publicConfig S
local notation "First" => RuntimeVerifier.first S.binary S.protocol.P Cfg
local notation "Data" => Σ A : RuntimeVerifier.System S.binary (C := S.protocol.Answer),
  Standalone.Application.StatementData A First
local notation "Body" => Standalone.Body S.g B (OpeningBody.Authentication S.g)
local notation "Point" => S.fmt.Point

def batchingPoint (request : S.fmt.Request) (frontend : Body)
    (H : Point → Digest × S.protocol.Answer) : Point :=
  (BackendPath.parent (encoding S metadata request).encoding
    S.protocol.cfg.initialLink ⟨frontend,fun _ => 0⟩ H S.g.batchingIndex).point

def statementAt (request : S.fmt.Request) (frontend : Body)
    (H : Point → Digest × S.protocol.Answer) : Option Data :=
  let point := batchingPoint S metadata request frontend H
  RuntimeAdaptive.statementAt S.binary S.protocol.P Cfg S.fmt.hashPublic point (point.priorAnswers H)

def batchingCoin (batchingSamples : S.protocol.Answer → RuntimeVerifier.RawSamples S.binary S.protocol.P Cfg)
    (request : S.fmt.Request) (frontend : Body) (H : Point → Digest × S.protocol.Answer) :
    JointResponse.Coin (First).participant :=
  RuntimeVerifier.batchingDecoder S.binary S.protocol.P Cfg batchingSamples
    (H (batchingPoint S metadata request frontend H)).2

end LfzkV2.Standalone.ZeroKnowledge.CompleteCanonicalVerifier
