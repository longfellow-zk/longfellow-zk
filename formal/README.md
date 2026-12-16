# Formal verification

## V2 extraction soundness

The numbered SHA-256 strand verifier has a checked Fiat–Shamir extraction
bound at the current mdoc rate-1/7 parameters. For every integer `0 <= Q < 2^127`,
consider any finite classical adaptive adversary making at most `Q` distinct
original SHA queries.

Let $P_{\mathrm{fail}}$ denote the probability that the verifier accepts
and the extractor fails to recover a witness satisfying the ordinary hash
constraints and signature circuit at the actual requested public inputs. The
extractor takes no oracle and decodes uniquely from the transcript, with no
candidate list, and both circuits use the same extracted pair. Then

$$
\begin{aligned}
P_{\mathrm{fail}}(Q)
&\le \frac{cQ}{q}
 + \left(1-\frac{c(q-1)}{2q}\right)
   \left[1-\left(1-\frac{2}{q-1}\right)^Q\right] \\
&\quad + \frac{\binom Q2+r+15}{q^2},
\qquad q=2^{128}.
\end{aligned}
$$

For every `Q < 2^127`, the full soundness failure probability is
**strictly less than 0.97**, with the cap rounded up to two decimal places.
`Mdoc.Soundness.averaged_nonvacuous` proves this strict conclusion. The primary
`ratio_le` and `averaged_ratio_le` endpoints use the exact `LfzkV2.Current.Soundness.Rate7.failureBound` above.

The exact parameter-dependent Polygero coefficient is

$$
c=\frac{C}{q^{12}}+\frac{qC}{\ell^{13}}
  +\left(1+\frac q\ell\right)\left(1+(L-1)T\right),
$$

where

$$
\begin{gathered}
C=\binom{2443}{374},\qquad T=\frac{\binom{866}{84}}{\binom{2443}{84}},\\
L=1272737905242889781956743699885451,\\
\ell=2^{256}-2^{224}+2^{192}+2^{96}-1.
\end{gathered}
$$

Thus $c=1.0000012312149082441647508747\ldots$, and Polygero is charged at exactly $c/q$. Lean defines this rational as
`LfzkV2.Current.Soundness.Rate7.polygeroConstant` and checks
`1.00000123121490824416 < c < 1.00000123121490824417`.
The complementary coefficient `1-c*(q-1)/(2*q)` follows from the shared-query
survival argument.

A convenient approximation for the mdoc circuit, valid for every $Q\ge0$, is

$$
P_{\mathrm{fail}}(Q)\le Q\,2^{-127}+Q^2\,2^{-257}+2^{-246}.
$$

The four-slot NEXT mdoc circuit has
`262 + 118 + 2*(19 + 11) + 7 = 447` rounds, so `r+15 = 462 < 2^10`.
The proof rounds the constant correction up to $2^{-246}$.
`Mdoc.Soundness.averaged_mdoc_approximation` proves this all-budget consequence.

`MdocRoundShape.rounds_eq` derives the total from the per-layer schedules.
[`check_mdoc_round_shapes.rs`](scripts/check_mdoc_round_shapes.rs)
checks the schedules and total against the current Rust compiler. Each layer
has its sumcheck rounds, a terminal and a combine round. A later layer's
weights follow alpha in the preceding combine answer. The seven other rounds
are witness selection, the two frontend openings (the prime top weights after
the fingerprint responses, the host top weights after the adapter's masked
quotients), the adapter's conversion, packing, joint Polygero batching and the
shared opening. The split challenge `eta` is drawn from the prime frontend's
last combine answer. The check is a Cargo binary that links the crate in
`../rust` by path; run it from `formal/scripts` with
`cargo run --release --bin check_mdoc_round_shapes`. The approximation takes a
supported-shape witness and derives the round bound internally.

Here `r` is the number of rounds: one per transcript boundary, the first draw
after a message, which ends a node with `ROUND`. The final seal
is counted separately. The numerical composition bound reads its geometry,
list capacities and field orders from the active certificate and parameter
modules. The generic profile interface bounds local charges by the shared
role maximum; the production theorem retains the exact Polygero coefficient
shown above. The certified parameters are
`(k,s,n,t)=(349,12,2443,84)`; the indexed Merkle heap has depth 12.
The bound includes arbitrary query repetitions and `Q = 0`. Its exact
`q - 1` denominator retains the nonzero-sampling correction.

[`Mdoc.Soundness.averaged_ratio_le`](lfzk-v2/LfzkV2/Current/Mdoc/Soundness.lean)
is the one-SHA endpoint. Arbitrary serialized proofs pass through the
complete-proof parser. Public setup hashes, ordinary strand nodes, indexed
PRF blocks, Merkle authentication and the final seal use the same byte
oracle. Setup answers are in a disjoint complementary domain. The theorem
holds for every fixed complementary slice. The averaged API uses a finite coin
that may jointly determine that slice and the adversary; these choices can be
correlated with each other and are independent of the remaining fresh protocol
oracle. `Q` bounds distinct inputs in the original adversary's full byte-oracle
trace for every coin and every total byte oracle. It is a worst-case bound,
including queries outside the protocol domain; repetitions count once.
Conditioning on setup answers and filtering the trace introduce no extra loss.

The endpoint constructs the mdoc metadata, quotient-advice decoder, layout,
frontend plans and rate certificate. `submitted_output`, `original_trace`,
`verifier_actual`, `event_verified`, `setup_merge` and `parameters_merge`
connect its event to the original submitted proof, original query log and
complete runtime verifier.

The extractor `Mdoc.Soundness.extract` takes no oracle. Its arguments are the
public setup (circuits, setup identifiers, challenge reader), the request and
proof bytes the adversary submits, and the adversary's own row trace. The row
trace is the wide-oracle trace: in that model a node query returns the node's
digest together with its whole row of PRF words, so the trace is the
adversary's own. Over raw SHA the experiment computes the rows from the
oracle at the PRF inputs of the adversary's queried nodes
(`Mdoc.Soundness.rowTrace`, `StrandRowTrace.ofLog`), including PRF words the
adversary never queried; the proof needs no argument about them. From the
trace the extractor reads the commitment cut of the submitted context
(`StrandCutObservation.logCut`) and every challenge, both the sumcheck
challenges that rebuild the statement and the backend challenge
(`StrandRowTrace.oracle`). It then decodes uniquely, as Polygero's
`scanRecoverAt` does: in each field the coin and response identify the good
columns, each committed row is uniquely decoded on them, and the recovered
tableau is projected to the selected cells (`Soundness.Runtime.traceRecover`,
`Application.StatementData.recover`). On an accepted proof outside the hash
exception every node on the accepted path is in the trace, so this equals
decoding the verifier's replay with the oracle
(`Soundness.Runtime.traceRecover_eq`, `StrandRowTrace.strand_oracle`); an
accepted proof with a missing path node is the hash exception, which the
bound already counts. The extractor forms no candidate list and reads no
list-decoding cutoff or list cap. Every
recovered pair satisfies the frontend rows
(`Application.Authentication.recover_rows`, from `scanRecoverAt_valid`), so it
is application-valid or the frontend's algebraic event holds for it. Outside
the backend events already in the bound (`Application.Authentication.BackendBad`:
recovery failure, a recovered tuple outside the committed list, a
fingerprint collision), it is the pair that early fingerprint selection picks
(`Application.Authentication.recover_eq_extract`). The analysis uses that
identification only to charge the frontend's algebraic event to a witness
fixed before the frontend challenges; the extractor itself never sees the
list. `Tests.EndpointStatements` checks that the extractor reaches Polygero's
unique decoder, no list-decoding definition, and no oracle, raw SHA table or
verifier replay.
Runtime acceptance, ordered query recovery, column agreement and algebraic
failure coverage are proved internally.

The [pencil-and-paper argument](survival/README.md) describes the complete assembly.

The leading shared-budget theorem is also available for every $Q\ge0$:

$$
P_{\mathrm{fail}}(Q)\le
\frac{2Q}{2^{128}-1}+\frac{\binom Q2+r+15}{2^{256}}.
$$

`Mdoc.Soundness.averaged_linear_ratio_le` proves it directly from the same
stopped search, common-witness cover and retained cost as the saturated bound.
The generic linear theorem has no restriction $pQ\le1$; that restriction is
needed only by the optional saturation argument. For $Q\ge2^{127}$ the
concrete endpoint extends the linear bound using probability being at most one.

`Mdoc.Soundness.averaged_polynomial_ratio_le` restates the linear bound in
polynomial form, also for every $Q\ge0$:

$$
P_{\mathrm{fail}}(Q)\le 2Q\,2^{-128}
 + \left(\frac{2Q^2}{1-2^{-128}}+r+15\right)2^{-256}.
$$

### Proof map

Read the chain top-down; each row is proved from the rows below it. The
linear and saturated bounds differ only in the survival estimate applied at
row 5; every other row is shared.

| # | Declaration | Module | Step |
|---|---|---|---|
| 1 | `Mdoc.Soundness.averaged_ratio_le` | [`Mdoc.Soundness`](lfzk-v2/LfzkV2/Current/Mdoc/Soundness.lean) | `event_implies_extraction_failure`: an accepted proof whose recovered pair is not valid for the hash and signature circuits at the request (`MdocWitness.valid_at_request`) is a row-2 event. |
| 2 | `Mdoc.OracleSoundness.averaged_ratio_le` | [`Mdoc.OracleSoundness`](lfzk-v2/LfzkV2/Current/Mdoc/OracleSoundness.lean) | Fixes the complementary setup slice (`setup_merge`, `residual_budget`, `event_eq`) and averages it and the adversary coin with no extra error. Domains: [`StrandDomains`](lfzk-v2/LfzkV2/Current/StrandDomains.lean), [`SHAOracle`](lfzk-v2/LfzkV2/Current/SHAOracle.lean), [`StrandRoutedObserver`](lfzk-v2/LfzkV2/Current/StrandRoutedObserver.lean). |
| 3 | `Mdoc.RuntimeSoundness.ratio_le` | [`Mdoc.RuntimeSoundness`](lfzk-v2/LfzkV2/Current/Mdoc/RuntimeSoundness.lean) | Builds the concrete `Soundness.Setup` and discharges the numerical premises with [`Soundness.RuntimeRate7`](lfzk-v2/LfzkV2/Current/Soundness/RuntimeRate7.lean) and [`Soundness.Rate7`](lfzk-v2/LfzkV2/Current/Soundness/Rate7.lean). |
| 4 | `Soundness.Composition.soundness` | [`Soundness.Composition`](lfzk-v2/LfzkV2/Current/Soundness/Composition.lean) | Transports raw SHA to named queries (`OracleTransport.observation_law`) and adds the hash exception (`Recovery.hashException_ratio_le`, [`Soundness.OracleBounds`](lfzk-v2/LfzkV2/Current/Soundness/OracleBounds.lean)). |
| 5 | `Soundness.Runtime.named_saturated_failure_le` | [`Soundness.Runtime`](lfzk-v2/LfzkV2/Current/Soundness/Runtime.lean) | Averages sampler residuals. Per residual, `Survival.CausalCharges.failure_le_support` (saturated, [`Survival.Hybrid`](survival/Survival/Hybrid.lean)) or `linear_failure_le_support` ([`Survival.SharedBudget`](survival/Survival/SharedBudget.lean)) turns rows 6 and 7 into a probability bound. |
| 6 | `Soundness.Runtime.stopped_failure_cover` | [`Soundness.StoppedCosts`](lfzk-v2/LfzkV2/Current/Soundness/StoppedCosts.lean) | Pointwise cover outside the hash exception: first transparent escape or retained cost at least one (`stopped_failure_indicator` states it as $\mathbf 1_F\le\mathbf 1_X+\mathbf 1_E+C$). |
| 7 | `Soundness.Runtime.conditioned_cost_mean_le` | [`Soundness.StoppedCosts`](lfzk-v2/LfzkV2/Current/Soundness/StoppedCosts.lean) | The retained Polygero and auxiliary hash cost has mean at most the opaque allowance per opaque query. |
| 8 | `Soundness.Recovery.accepted_recovery_or_hash` | [`Soundness.Recovery`](lfzk-v2/LfzkV2/Current/Soundness/Recovery.lean) | An accepted run recovers the ordered path and opened columns, or pays a hash charge, or lies in the hash exception. |
| 9 | `Soundness.Runtime.accepted_cover` | [`Soundness.Transport`](lfzk-v2/LfzkV2/Current/Soundness/Transport.lean) | On the recovered path, extraction failure triggers one local charge (`Soundness.LocalCharges.decoded_cover`). A recovered pair that is not application-valid gives a backend event or the frontend event of the early-selected pair (`Application.Authentication.extraction_failure_cover`, [`ApplicationCover`](lfzk-v2/LfzkV2/Current/ApplicationCover.lean)). |
| 10 | `Soundness.LocalCharges.prefixCharge_eq_runtime` | [`Soundness.LocalCharges`](lfzk-v2/LfzkV2/Current/Soundness/LocalCharges.lean) | Local charges at the original commitment cut read only the strict query prefix ([`Protocol.PrefixState`](lfzk-v2/LfzkV2/Current/Protocol/PrefixState.lean)); `single_mean` and `pair_mean` fit the role budgets. |
| 11 | `Survival.QueryStep.step_le` | [`Survival`](survival/README.md) | Generic chronological survival and stopped-search accounting, with no V1 or V2 dependencies. |

The modules `Soundness.Runtime`, `Soundness.Transport` and
`Soundness.StoppedCosts` share the namespace `LfzkV2.Current.Soundness.Runtime`.

The composition takes typed setup, sampler and adversary records. Shared
[`Protocol.Setup`](lfzk-v2/LfzkV2/Current/Protocol/Setup.lean) owns public runtime
data. [`Protocol.ExecutionSampler`](lfzk-v2/LfzkV2/Current/Protocol/ExecutionSampler.lean)
owns the executable callback; [`Protocol.Sampling`](lfzk-v2/LfzkV2/Current/Protocol/Sampling.lean)
adds role factors and the soundness balance law. Privacy and completeness do
not import that latter module.
[`Protocol.Execution`](lfzk-v2/LfzkV2/Current/Protocol/Execution.lean) owns the
original/verifier trace observation and the original-query-bounded adversary.
Soundness setup adds structural layout, framing and resource constraints;
failure coverage and stopped-cost estimates are proved by the composition.

Shared runtime helpers have one owner: `RuntimeVerifier` contains the public
configuration and response codecs; `RuntimeSource` constructs the selected
witness source and its sampling laws; `RuntimeShape` relates generated circuits
to their public schedule. `CertifiedProfile` owns the certified parameter
budget; `RoleBudgets` combines the disjoint application and backend allowances.
Public oracle-dependent setup and its finite family live together in
`Mdoc.PublicSetup`. For frontend privacy, `FrontendRoleWrites` owns role/write
correspondence and `FrontendScheduleLength` owns query-prefix length facts.
Callers use these owning namespaces directly. The source and declaration
audits reject retired implementation paths and compatibility exports.

The original-query collision allowance is `Q(Q-1)/(2*2^256)`. Missing
transcript nodes, an unqueried final seal and a fresh hit on one indexed
Merkle path account for the remaining hash correction. Verifier replay
does not enlarge the adversary's query budget. Transparent application/opening tests use chronological survival. Opaque
Polygero and auxiliary hash costs spend disjoint slots of the stopped original
query budget. Sampler residuals are averaged before the raw hash bound.

The theorem assumes a classical ideal SHA oracle. It takes the challenge
reader as one [`Protocol.Sampler`](lfzk-v2/LfzkV2/Current/Protocol/Sampling.lean)
per coin: a reader of whole role blocks from a boundary's PRF stream whose
values are each read by equally many streams. Its deployed corollary
[`Mdoc.Soundness.averaged_ratio_le_rust`](lfzk-v2/LfzkV2/Current/Mdoc/Rust.lean)
fixes the reader to the Rust reader,
[`Protocol.RustSampler.sampler`](lfzk-v2/LfzkV2/Current/Protocol/RustSampler.lean),
and has no sampler premise: the model reads each role's draws in Rust's order
and byte widths, with Rust's rejection of out-of-range and zero values, lazily
from the PRF blocks up to Rust's counter limit, and proves the balanced law,
positive fibers and an abort bound. Trusted fields,
canonical scalar codecs, trusted application circuits and static public
resource bounds are explicit model inputs. Rust correspondence is established
through source review and tests; machine-level refinement and extractor
running-time bounds remain open. The endpoint's axiom tests report only
`propext`, `Classical.choice` and `Quot.sound`.

## Zero knowledge

[`Mdoc.ZeroKnowledge.statClose`](lfzk-v2/LfzkV2/Current/Mdoc/ZeroKnowledge.lean)
proves statistical zero knowledge for the complete numbered-strand mdoc
runtime model, with public setup computed from the same SHA oracle used by
the proof and observer. For every bounded classical observer and every
observable event `E`,

$$
\left|\Pr[\mathrm{real\ view}\in E]-\Pr[\mathrm{simulated\ view}\in E]\right|
\le \frac{Q_{\mathrm{pre}}+Q_{\mathrm{post}}}{2^{256}}.
$$

`Qpre` and `Qpost` bound the observer's raw calls before and after the proof,
including repetitions. The view retains both query/answer traces, arbitrary
private context, the adaptive public request, the canonical proof or failure,
and the final seal. The simulator has no witness argument. Witness validity
is required only for contexts reached by the prior observer, using setup
derived from that same oracle. This validity and the stated basis/generator
checks derive backend truth; hash noninterference is a theorem about the typed
hash topology (below), not a premise. No execution or simulation certificate
is assumed.

The proof separates the three complete-view experiments:

$$
\mathrm{Real}_w \approx_{(Q_{\mathrm{pre}}+Q_{\mathrm{post}})/2^{256}}
\mathrm{Ghost}_w \equiv \mathrm{Sim}.
$$

Independent leaf labels replace salted leaf hashes in the ghost experiment.
[`StrandCanonicalExactSimulation.ghost_sameDistribution`](lfzk-v2/LfzkV2/Current/ZeroKnowledge/StrandCanonicalExactSimulation.lean)
proves the exact second step using one joint frontend/backend coin bijection.
[`StrandCanonicalCommitmentHiding.commitment_hiding`](lfzk-v2/LfzkV2/Current/ZeroKnowledge/StrandCanonicalCommitmentHiding.lean)
proves the statistical first step. Honest execution lives separately in
[`StrandCanonicalExecution`](lfzk-v2/LfzkV2/Current/ZeroKnowledge/StrandCanonicalExecution.lean),
so completeness does not import the privacy assembly.

Only disclosed leaf answers are installed;
a prior-query conflict retains the original oracle and produces failure.
Strand nodes, PRF blocks and the final seal are ordinary oracle evaluations.
There is no digest-collision exception or second statistical hiding loss.

A finite all-branch support is derived for setup, protocol, and both observers.
Pointwise equalities prove that outside answers cannot affect either complete
view. Public identifiers need not be independent: their actual hash evaluations
are included, and setup is preserved while the leaf coordinates vary. No
finite type of all byte strings, finite private-state type, or caller-supplied
support certificate is assumed.

[`Mdoc.VerifierPrivacy.acceptance_probability`](lfzk-v2/LfzkV2/Current/Mdoc/VerifierPrivacy.lean)
compares the actual runtime verifier's acceptance probabilities within the same
bound: the simulator's output is accepted as often as the honest proof, up to
the privacy error. This is not reader privacy in the ISO/IEC 18013-5 sense,
which hides the reader's request or identity from the holder. The verifier
observer is proved equal to the indexed verifier, including sampler-failure
rejection, tuple authentication and the final seal. Rejection
and abort outcomes are retained; the theorem does not assume an always-accepting
simulator.

[`statClose_at_query_budget`](lfzk-v2/LfzkV2/Current/Mdoc/ZeroKnowledge.lean)
checks that `Qpre + Qpost <= 2^128` gives ideal-model error at most `2^-128`.
When verification is included as a later observer, its raw calls count in
`Qpost`. All new endpoint axiom checks permit only `propext`, `Classical.choice`
and `Quot.sound`.

[`Mdoc.Completeness.accepts`](lfzk-v2/LfzkV2/Current/Mdoc/Completeness.lean)
proves deterministic completeness: when the challenge reader returns a value at
every ordinary boundary, the honest prover (`prove`, the actual experiment's
prover at one request and witness) returns a proof and the runtime verifier
accepts it. `some_accepts` shows that every returned proof is accepted, and
`prove_some` that the prover returns one. Parsing, backend truth,
original-column authentication and final sealing are derived from ordinary
witness truth and execution. For the Rust reader,
[`Mdoc.Completeness.accepts_rust`](lfzk-v2/LfzkV2/Current/Mdoc/Rust.lean)
bounds the failure probability: over uniform SHA answers at the PRF inputs,
with all other answers arbitrary, the honest prover fails to return an accepted
proof with probability at most `2^-128` when each boundary's reject-free width
is at most `2^40` bytes and there are fewer than `2^64` boundaries. The bound
covers every PRF key at once, so it needs no argument about which boundaries a
run reaches.

[`Mdoc.Runtime`](lfzk-v2/LfzkV2/Current/Mdoc/Runtime.lean) supplies the same
typed protocol setup to soundness, privacy and honest execution. The
oracle-selected privacy setup is proved equal to that concrete setup.
Privacy and completeness use `Protocol.ExecutionSampler`, which
contains only the executable callback; sampler balance is required separately
by soundness. [`Mdoc.ZeroKnowledge.statClose_rust`](lfzk-v2/LfzkV2/Current/Mdoc/Rust.lean)
and `Mdoc.VerifierPrivacy.acceptance_probability_rust` instantiate them with the
Rust reader. `Protocol.Execution.PublicView` names the proof, observer result
and before/after traces without exposing private prover execution.

The premises of the four deployed corollaries can hold together:
[`Tests.MdocInstance`](lfzk-v2/LfzkV2/Current/Tests/MdocInstance.lean) and
[`Tests.MdocPrivacyInstance`](lfzk-v2/LfzkV2/Current/Tests/MdocPrivacyInstance.lean)
discharge every one for a toy instance (empty hash fragments, an input-only
signature circuit, an abstract GF(2^128)), and show that every boundary fiber
of the Rust reader there is positive.

These are ideal-oracle bounds. No numerical SHA-256-to-random-oracle
comparison is proved; the trusted circuit, field and representation premises
remain explicit, and so does the reader for the endpoints that take one.

## Standalone V2 proof

The standalone proof (`ZkProver` and `ZkVerifier`, format `LFV9`, one
GF(2^128) participant) has its own endpoints in `LfzkV2.Standalone`, the
one-field counterparts of the mdoc endpoints. They hold at one fixed setup
(the trusted circuit and the statement constants are public parameters) and
for every `Standalone.CertifiedProfile`.

- **Extraction soundness.**
  [`Standalone.Extraction.ratio_le`](lfzk-v2/LfzkV2/Standalone/Extraction.lean):
  for every `Q` and every finite classical adaptive adversary making at most
  `Q` distinct original SHA queries, the probability that the complete proof
  parses and the verifier accepts while the extractor returns no witness that
  the trusted circuit accepts at the submitted request's public bits is at
  most

  $$
  \frac{2Q}{q-1}+\frac{\binom Q2+r+\lceil\log_2 n\rceil+3}{2^{256}},
  \qquad q=2^{128},
  $$

  where `r` counts the transcript boundaries and `n` the columns. The
  extractor `Standalone.Extraction.extract` takes no oracle and decodes
  uniquely from the transcript, as the mdoc extractor does. It reads the raw
  trace through verification (`Standalone.Extraction.trace`): every SHA
  input with its answer, the adversary's queries followed by the verifier's,
  each answer taken at its first occurrence. Verification queries every PRF
  word that decoding reads, and outside the hash exception the adversary
  queried the proof's root node, which ends the commitment cut before any
  verifier query (`Soundness.Runtime.traceRecover_eq`).
  [`Standalone.RuntimeSoundness.linear_ratio_le`](lfzk-v2/LfzkV2/Standalone/RuntimeSoundness.lean)
  is the same bound for the runtime failure event.
- **Zero knowledge.**
  [`Standalone.ZeroKnowledge.statClose`](lfzk-v2/LfzkV2/Standalone/ZeroKnowledge.lean)
  compares the honest runtime prover on the witness with a witness-free
  simulator under one shared SHA random oracle: an adaptive request chosen
  by an observer program, both raw observer traces, and the complete proof
  with its Merkle openings and final seal. For every finite raw window
  containing the Merkle leaf addresses, the views are within
  `(Q_pre+Q_post)/2^256`; `statClose_at_query_budget` gives `2^-128` for at
  most `2^128` observer queries. Its premises are the circuit truth at every
  reachable request, `2t-1 <= k`, `t(ceil(log2 n)+1) <= 2^32-1` and a unit
  basis element at the packing pivot.
- **Profiles.**
  [`Standalone.Parameters.Rate7`](lfzk-v2/LfzkV2/Standalone/Parameters/Rate7.lean)
  certifies every entry of `zk_tool`'s `RATE7_PROFILES` (`k = 192` to
  `1536`, `n = 7k`) and proves the two numerical ZK premises for each. Where
  the least cutoff above the Johnson radius fits the opening budget, the
  Johnson count bounds a list; the other lists use the `Hash` and `Signature`
  certificates (the active lists at `k = 512` and `416`) or Hahn certificates
  of their own. `zk_tool`'s `standalone` manifest records the same cutoffs
  and caps for every catalog profile; `check-profiles` checks every budget
  exactly and `certify-hahn` binds each row to its Lean certificate.
- **Tests.**
  [`Standalone.Tests.TaggedFormat`](lfzk-v2/LfzkV2/Standalone/Tests/TaggedFormat.lean)
  reads the `binary_zk_comparison` transcript, nodes 0 to 9, with the
  one-field codecs;
  [`Standalone.Tests.EndpointStatements`](lfzk-v2/LfzkV2/Standalone/Tests/EndpointStatements.lean)
  pins the endpoint statements and checks the extractor as
  `Tests.EndpointStatements` does for mdoc.

Compared with the mdoc endpoints, the standalone endpoints state the linear
soundness bound only, at a fixed setup (no averaging over setup slices), and
have no completeness, verifier-privacy or Rust-reader corollaries. The model
boundary is the same: a trusted circuit, an ideal SHA-256 oracle, and Rust
correspondence by review and tests.

## Assumptions and remaining correspondence obligations

These are the premises and limits of the current mathematical results. A
successful kernel check establishes the stated implications; it does not
establish that a cryptographic implementation satisfies their premises.

- **Classical ideal oracle and ideal sampling.** One SHA random oracle has
  independent uniform 256-bit answers at distinct byte inputs and consistent
  repeated answers. Canonical domain separation and the oracle-coordinate
  split are proved. The soundness endpoints take a reader with the balanced
  role-block law (`Protocol.Sampler`); for the Rust reader
  (`Protocol.RustSampler`) the law, nonzero coordinates and ordered openings
  without replacement are proved from its byte-level draws, so the deployed
  corollaries in `Mdoc.Rust` have no sampling premise. The binary field and
  its packing basis, which fixes the bit order, remain model inputs, as does
  each frontend role's coordinate order (`FrontendSchedule`). The current soundness
  and numbered-strand privacy endpoints use this single-SHA model. The
  numbered-strand privacy coupling preserves the supplied physical readers,
  including their failure branches; it does not need a separate uniformity
  hypothesis for field challenges. Concrete SHA-256 distinguishing bounds
  and quantum-oracle security remain outside these results.
- **Fresh private randomness for privacy.** Prover masks, pads, commitment nonces and
  the other private coins are independent and uniform. The normal Rust mdoc
  entry point obtains randomness from the operating system. APIs accepting
  a caller-supplied generator require the same randomness property. Merkle
  nonces have 256 bits; they are not assumed collision-free.
- **Fields and representations.** The modeled fields satisfy their field
  laws; bases and scalar representations have their declared cardinality,
  canonical encoding and injectivity properties. The ZK specialization
  explicitly requires binary basis coordinate zero equal to one and that
  the adapter's fixed base X, the polynomial-basis element encoded as 2,
  pass the primitive-generator check (`Adapter.Mdoc.generatorCheck`). For the
  concrete field `F_2[X] / (X^128 + X^7 + X^2 + X + 1)` with its polynomial
  basis, `ConcreteGF128.generatorCheck_true` and `ConcreteGF128.polynomialX_order`
  prove this directly in the Lean kernel without `native_decide`. X is
  fixed, so the runtime does not repeat the check per proof: the Rust unit
  test `adapter_base_is_primitive` also checks it on every arithmetic backend.
  Rust limb arithmetic, finite-machine operations and compiler correctness
  are source-correspondence obligations, not additional Lean theorems.
- **Trusted application circuits and archives.** Extraction returns a
  witness satisfying the supplied circuits, not an independently formalized
  ISO mdoc/CBOR specification. Privacy requires signature satisfaction and
  ordinary hash-witness satisfaction, `MdocWitness.HashValid`, at reached
  requests. The hash circuit is archived at its natural width. The split
  mask R (256 bits), the two 10-bit quotient pads and the adapter's virtual
  leaves follow its inputs, and each sumcheck component reads only its own
  input prefix. Separation is therefore structural: for a typed hash
  topology, `HashCircuit.readDisjoint` proves that ordinary
  hash gates, assertions and carried outputs read neither that suffix nor
  adapter wires, and `MdocWitness.hashChecks_prefix`
  concludes that the hash checks depend only on `[public | hash private]`.
  Lean composes extraction with request readback and ordinary hash validity
  (`MdocWitness.hashValid_of_satisfies`). The adapter is a fixed product-tree
  fragment whose per-proof leaves are virtual inputs: affine functions of
  committed bits that constraint compilation substitutes like public inputs.
  There is no per-proof adapter circuit. There is no range assertion on R:
  `Handoff.product_handoff` handles arbitrary bits of R through their residue
  modulo the prime. Rust enforces prefix reads in sumcheck; the
  correspondence of the archived circuits with their Lean typed topology
  remains an explicit premise. Rust's normal loader, `Instance::load`
  (`rust/src/mdoc/runtime/v2/circuits.rs`), checks the archive's combined ID and
  version against the request's trusted spec, recomputes each segmented
  circuit ID and checks it against its archive entry, and checks both
  circuits' public-input counts against the request.
  Trust therefore includes the circuits selected by the spec and their
  application semantics; payload IDs are verified at load time.
- **Statement setup bytes.** The statement messages after the combined hash
  (`Circuit`, `CommitmentLayout`, `AdapterLayout`, `JointGeometry`) are fixed
  setup bytes in the model (`MdocIdentifiers.Identifiers`), except the adapter
  fragment's identifier in its `Circuit` message, which the model computes
  from the hash circuit's shape (`MdocIdentifiers.fragmentId`), as Rust does.
  The composed bytes equal the Rust encoding by the golden tests
  (`LfzkV2.Current.Tests.TaggedFormat`).
  The endpoints hold for that fixed deployed setup; Lean does not prove that
  these bytes determine the circuits, layouts and geometry the verifier uses
  (transcript I3), which the Rust tests check instead.
- **Request encoding.** The Lean request consists of the session context, the
  binary public bits and the prime public inputs, and the theorem holds at
  whatever public vectors the request carries. How the Rust verifier derives
  those vectors from an application request lies outside the model:
  - the device-authentication digest `e2`, SHA-256 of the COSE
    `Sig_structure` over `DeviceAuthentication` (session transcript, docType,
    empty namespaces), computed by `compute_transcript_hash`; the session
    transcript must be exactly one CBOR item (`Request::check`), so the
    preimage determines the (session transcript, docType) pair;
  - the length-prefixed encoding of the time, attribute identifiers and
    values, docType and namespace into public bits (`push_input_hash`);
  - parsing of the issuer public key.

  Binding a proof to its session and to the requested attribute values
  therefore rests on this Rust code, which is reviewed and tested but not
  proved.
- **Public setup and resource bounds.** Trusted sparse topology, canonical
  scalar codecs, capacity/address/serialization bounds and the concrete
  hash-depth restriction are explicit. Current parameter certificates,
  sampler projections, advice decoding, adapter leaf definitions,
  authenticated row layouts and failure coverage are constructed and
  proved; no caller-supplied execution or soundness certificate replaces
  those proofs. The geometry requires a binary host participant whose packing degree
  exceeds one (`Geometry.packingNontrivial`), as the deployed setup does
  (`ApplicationSetup` `degree_gt`). At degree one Rust reads the Polygero
  batching draw from the preceding node (transcript I7), where the Lean
  schedule would end an empty node, so a host of packing degree one is
  outside the model.
- **Adversary and witness scope.** The adversary is classical and makes
  finitely many calls within the stated budgets; extraction counts distinct
  original raw SHA inputs. Privacy permits arbitrary retained private context
  and adaptive public requests. The witness policy is a function of the full
  context retained by the prior observer, so two contexts with the same public
  request may select different witnesses. The numbered-strand theorem requires
  valid witnesses only for contexts actually reached under setup computed from
  the same oracle; unreachable policy branches impose no validity obligation.
  Witness selection is fixed at that context before proof generation; the
  simulator remains witness-free.
- **Evaluation domain.** No transcript message binds the evaluation-domain
  identity: the verifier fixes it (`EvaluationDomain`), and Merkle hashing
  uses a fixed domain. Its correctness is a trusted-configuration premise.
- **Pure-foreign storage.** Pure-foreign storage is specified, and its row
  batching is modeled (`RowBatching`, `PureHandoff`, `PureComposition`). No
  application may use it until an application model lists its events and
  charges them in its schedule, an adapter budget covers its larger quotient
  width, and a zero-knowledge endpoint covers a participant with no prime
  commitment.
- **Unbound surfaces.** Static Polygero statements (`LinearStatement::new`),
  the bare Polygero body codec and standalone verify, and
  `Transcript::bound_for_test` exist only in test builds (`testonly`), and the
  transcript does not bind them. The traits `Statement`, `SetupMessage` and
  `Message` are open, but no prove, verify or read entry point accepts an
  outside `Statement`. The composition (`foreign`) and its statement
  constructor `Composition::statement` are crate-private, so the
  composition's identity message comes only from an application inside the
  crate (mdoc's `Identity`): an application's identity encoding is trusted
  crate code.
- **Efficiency and implementation.** Extraction searches no list and makes no
  oracle query. Apart from replaying the verifier's decoding from the row
  trace, it computes each field's good columns and uniquely
  decodes each committed row on them within the unique-decoding radius
  (`r+w+2s` at most the number of good columns). The unique decoder is treated
  as computable: unique decoding of Reed–Solomon codes within half the minimum
  distance is classical (Berlekamp–Welch). The Lean decoder is a noncomputable
  specification (`recoverOnAt` chooses the unique row decodings), so the
  extractor's polynomial running time is argued on paper, not formally. The explicit public
  simulator has no witness argument and performs no search: it runs the prior
  observer, samples its tapes, reads the verifier's challenges and applies
  linear maps and Reed–Solomon interpolation
  (`PolynomialDirect.responsePolynomial`, `PolygeroZk.basePolynomial`). Those
  Lean definitions are noncomputable specifications of interpolation, which is
  treated as computable, so the simulator's polynomial running time is likewise
  argued on paper, not formally. Rust correspondence is reviewed and tested, rather than a
  mechanized refinement. A complete Rust-to-Lean verifier replay vector remains
  absent. The separate honest-acceptance theorem covers every successfully
  returned proof, including indexed authentication and the final seal. No timing,
  memory-observation or other implementation side-channel theorem is claimed.

## Component libraries and V1

The [recursive Polygero development](polygero/README.md) preserves its
paper-facing public-coin extraction and false-statement soundness results,
including the certified failure bound `1 - product(1 - epsilon_i)`. The
protected declarations and their contracts are unchanged.

The current V2 verifier uses the [sumcheck](sumcheck-v2/README.md),
[witness-selection](witness-selection/README.md),
[dual-packing](dual-packing/README.md), [Polygero](polygero/README.md) and
[numbered-transcript](transcript-v2/README.md) libraries. Their component
algebra, completeness, masking, query-accounting and sampling results remain
available. Shared helpers keep their existing namespaces; obsolete V2
implementation endpoints are no longer public or registered as current tests.

For all four v7 hash profiles, the annotated V1 model bounds acceptance at
the replayed MAC multiplier with failed witness extraction by
`(N + tA) / 2^125` when `N + tA > 0`. The zero-query bound is
`33628000 / 2^256`. The V1 simulator's distinguishing advantage is at most
`Q / 2^256 + 2^-360`
with independent typed Merkle oracles and MAC zero-pattern leakage.
The [V1 README](lfzk-v1/README.md) gives both statements and their premises.
V1's generic statistical couplings remain shared dependencies of current
V2 privacy.

The [Ligero development](ligero/README.md) contains Reed–Solomon distance,
agreement/list bounds, Delsarte/Hahn certificates, response-assisted extraction,
and Merkle/query bookkeeping. The [EC/ECDSA development](circuits) and both
sumcheck libraries remain available. The V1 security certificates use
[Sumcheck V1](sumcheck-v1/SumcheckV1/README.md); the current V2 construction uses
[Sumcheck V2](sumcheck-v2/README.md).

The default build includes the exact [runtime Hahn certificates](parameters/hahn/RuntimeHahn/APITest.lean)
and the [production joint mdoc profile](parameters/polygero/MdocJointProfile.lean).
The latter re-exports the active `(k,s,n,t) = (349,12,2443,84)` certificate
with both witness-selection list bounds and the joint active-family bound.
The Rust parameter tool checks this profile's joint budget separately from
its universal tuning catalog. Its Lean check binds the manifest's geometry,
cutoffs and list caps to this certificate.

The retained numerical certificates cover V1, the live V2 parameter catalog
and the Polygero paper's benchmark table. Independent kernel identities share
bounded source chunks, avoiding an import and compiler startup for each small
degree. Each chunk checks its identities serially; independent chunks build
in parallel. The generator reproduces this layout.

The default build also includes the
[Polygero parameter certificates](parameters/polygero). These use checked
integer identities and proved interpolation, without a native-evaluation axiom.
The package uses Lean 4.31.0 and the compatible Mathlib checkout at
`../../mathlib4`, relative to `formal/`.

## Bounded soundness checks

`python3 scripts/check_soundness.py` checks the survival library and the current
API aggregate, including the existing zero-knowledge tests. It checks local
dependencies sequentially through Lake, with a 180-second deadline for each
invocation. Lake workers use two Lean threads and a 4,096 MiB Lean memory cap;
proof heartbeat limits are unchanged. Logs and timing JSON are written to
`.lake/soundness-check/`. A focused check is
`python3 scripts/check_soundness.py LfzkV2.Current.Mdoc.Soundness`.

Check import boundaries without building with
`python3 scripts/check_soundness.py --imports-only`.
For a full rebuild with bounded workers, use:

```sh
lake env python3 scripts/rebuild_lean.py --jobs 2 --threads 2 --memory-mib 4096 --module-timeout 60
```

This full-source command includes retained modules outside the default import
closures and honors each library's declared compiler options, including V1's
explicit implicit-variable compatibility settings. The declaration audit
imports the default component roots, including survival and circuit libraries;
it checks declarations and their transitive axiom dependencies. The source
audit also requires every current test to be directly imported by its aggregate,
and every Lean name (by its last component) and Rust test name that a
`rust/**/DESIGN.md` cites to exist.

The rebuild writes per-module times and peak memory to its report under
`.lake/`.
