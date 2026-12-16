import LfzkV2.Standalone.Extraction
import LfzkV2.Standalone.ZeroKnowledge
import LfzkV2.Current.Tests.EndpointStatements

/-! Pin the exact statements of the standalone endpoints, with the
fingerprint of `Current.Tests.EndpointStatements`: an endpoint's type
together with the type and body of every project definition it depends on,
transitively. Any change to what an endpoint states, including a change to a
definition it mentions, fails this module until the pinned value is updated
after review. Each endpoint must reach the definitions that carry its meaning
(`required`). The soundness extractor `Standalone.Extraction.extract` must
decode uniquely from the transcript: it reaches Polygero's unique decoder and
no list-decoding definition (`uniqueDecoder`, `listDecoding`). It must also
take no oracle: it reaches no oracle of the soundness experiment, no raw SHA
table and no verifier replay (`straightLine`). The endpoints use only the
standard axioms. -/
namespace LfzkV2.Standalone.Tests.EndpointStatements
open Lean Elab Command
open LfzkV2.Current.Tests.EndpointStatements (fingerprint)

/-- Reviewed statement fingerprints. Update a value only after reviewing the
statement change it reflects. -/
def pinned : List (Name × UInt64) := [
  (``Standalone.Extraction.ratio_le, 4815005061740328788),
  (``Standalone.RuntimeSoundness.linear_ratio_le, 14569407818316207767),
  (``Standalone.ZeroKnowledge.statClose, 15157183172643020893),
  (``Standalone.ZeroKnowledge.statClose_at_query_budget, 8550576972054578214)]

/-- Definitions each endpoint must reach: its event or experiment, its
witness premise, and the profile and runtime it is stated for. -/
def required : List (Name × List Name) := [
  (``Standalone.Extraction.ratio_le,
    [``Standalone.Extraction.event, ``Standalone.Extraction.Valid, ``Standalone.Extraction.extract,
      ``Standalone.Extraction.trace, ``Standalone.Soundness.Runtime.verifierReplay,
      ``Standalone.Soundness.Runtime.traceRecover, ``Standalone.Soundness.Runtime.traceOracle,
      ``Merkle.QueryTable.answer,
      ``Current.StrandCutObservation.logCut, ``Standalone.Application.StatementData.recover,
      ``RecursivePolygero.scanRecoverAt, ``Standalone.Runtime, ``Standalone.CertifiedProfile]),
  (``Standalone.RuntimeSoundness.linear_ratio_le,
    [``Standalone.RuntimeSoundness.event, ``Standalone.RuntimeSoundness.program,
      ``Standalone.RuntimeSoundness.rate, ``Standalone.Soundness.Runtime.rawFailure,
      ``Standalone.Runtime, ``Standalone.CertifiedProfile]),
  (``Standalone.ZeroKnowledge.statClose,
    [``Standalone.ZeroKnowledge.honest, ``Standalone.ZeroKnowledge.simulate,
      ``Standalone.ZeroKnowledge.Reachable,
      ``Standalone.ZeroKnowledge.StrandCanonicalExecution.rawReal,
      ``Standalone.ZeroKnowledge.StrandCanonicalExperiments.rawSimulate,
      ``Standalone.ZeroKnowledge.FrontendCanonicalRows.Valid,
      ``Standalone.ZeroKnowledge.StrandCanonicalHiding.leafWindow,
      ``Standalone.Protocol.ExecutionSampler, ``Standalone.Runtime]),
  (``Standalone.ZeroKnowledge.statClose_at_query_budget,
    [``Standalone.ZeroKnowledge.honest, ``Standalone.ZeroKnowledge.simulate,
      ``Standalone.ZeroKnowledge.FrontendCanonicalRows.Valid])]

/-- The unique decoder that the soundness extractor must reach: Polygero's
transcript-assisted scan and its row-wise decoding on the good columns. -/
def uniqueDecoder : List Name := [
  ``RecursivePolygero.scanRecoverAt, ``RecursivePolygero.recoverOnAt,
  ``Standalone.Application.StatementData.recover]

/-- What the extractor must not reach: the commitment-only candidate list,
the outside-list event, fingerprint selection from the list, and the list
cutoffs and list-size caps of the certificate. The extractor reaches the
certificate's structure for the code geometry (`n`, `k`, `s`, `t`), but reads
none of these fields. -/
def listDecoding : List Name := [
  ``RecursivePolygero.Counting.committedCandidates, ``RecursivePolygero.Counting.committedCandidate,
  ``RecursivePolygero.NonrecursiveFS.decodedOutsideList,
  ``Standalone.Selection.Context.extract, ``Current.Selection.Context.extract, ``WitnessSelection.select,
  ``Standalone.Application.Authentication.context, ``Standalone.Application.Authentication.BackendBad,
  ``Standalone.CertifiedProfile.cutoff, ``Standalone.CertifiedProfile.binaryCutoff,
  ``Standalone.CertifiedProfile.binaryList, ``Standalone.CertifiedProfile.activeCutoff,
  ``Standalone.CertifiedProfile.activeList, ``Standalone.CertifiedProfile.threshold,
  ``RecursivePolygero.HahnSystemCertificate.listBound]

/-- What the extractor must not reach, since it takes no oracle: the oracle,
raw inputs and event of the soundness experiment, the raw SHA table, the
verifier's replay, decoding and decision on an observation, and the
experiment's trace, which the extractor receives only as data. -/
def straightLine : List Name := [
  ``Standalone.RuntimeSoundness.Raw, ``Standalone.RuntimeSoundness.oracle,
  ``Standalone.RuntimeSoundness.event, ``Standalone.Extraction.event,
  ``Standalone.Soundness.OracleTransport.rawSHA, ``Standalone.Soundness.OracleTransport.rawView,
  ``Standalone.Soundness.OracleTransport.other,
  ``Current.Soundness.OracleTransport.rawSHA, ``Current.Soundness.OracleTransport.rawView,
  ``Standalone.StrandAuthentication.replay, ``Current.StrandAuthentication.replay,
  ``Current.Protocol.Observation.decoded, ``Current.Protocol.Observation.decision,
  ``Standalone.Protocol.Observation.decoded,
  ``Standalone.Soundness.Runtime.viewAuthentication, ``Standalone.Soundness.Runtime.viewRecover,
  ``Standalone.Soundness.Runtime.verifierReplay, ``Standalone.Extraction.trace]

run_cmd do
  let env ← getEnv
  let mut changed : Array MessageData := #[]
  for (name, expected) in pinned do
    unless env.contains name do
      throwError "Pinned endpoint {name} no longer exists"
    let (actual, _) := fingerprint env name
    unless actual == expected do
      changed := changed.push m!"{name}: {actual} (pinned {expected})"
  unless changed.isEmpty do
    throwError "Endpoint statements changed; review, then update the pins:\n{MessageData.joinSep changed.toList "\n"}"
  -- The endpoints use only the standard axioms.
  for (name, _) in pinned do
    for ax in ← collectAxioms name do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom in {name}: {ax}"
  -- Each endpoint's fingerprint must cover the definitions that carry its meaning.
  for (endpoint, requiredList) in required do
    let (_, reached) := fingerprint env endpoint
    for name in requiredList do
      unless reached.contains name do
        throwError "Endpoint fingerprint of {endpoint} does not cover {name}"
  -- Every name the checks below exclude exists, so a rename cannot silently pass.
  for name in uniqueDecoder ++ listDecoding ++ straightLine do
    unless env.contains name do
      throwError "Checked definition {name} no longer exists"
  -- The soundness extractor decodes uniquely from the transcript, never from a list.
  let (_, reached) := fingerprint env ``Standalone.Extraction.extract
  for name in uniqueDecoder do
    unless reached.contains name do
      throwError "The soundness extractor does not reach the unique decoder {name}"
  for name in listDecoding do
    if reached.contains name then
      throwError "The soundness extractor reaches the list-decoding definition {name}"
  -- The soundness extractor takes no oracle.
  for name in straightLine do
    if reached.contains name then
      throwError "The soundness extractor reaches {name}"

end LfzkV2.Standalone.Tests.EndpointStatements
