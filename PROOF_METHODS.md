# Proof methods for the problem catalogue

Use a warmup when it tests a technique needed by a harder problem. If a proof stalls on an interval endpoint, try a textbook target that mixes natural and real intervals. If the mathematics is familiar but the relevant Lean theorem is unclear, pick a known special case that should follow from Mathlib. Return to the harder problem when the smaller case yields a usable lemma, rewrite, or counterexample.

The catalogue distinguishes textbook results, finite tests and helper lemmas under `warmup`. Its `known` label covers established research results. A missing proof in this pinned source can already exist in another repository.

## Turning a bound on runs into a local repetition

**When it applies.** One formulation bounds the longest run before an endpoint. The other asks for a repeated value inside every sufficiently late interval.

**Erdős 945.** Let τ count divisors and let F(x) be the longest run of consecutive positive integers up to x with distinct τ values. Given the bound on F, take k to be the integer part of (log x)^(M+1), where M bounds the original exponent. A run of length k starting after the integer part of x ends by y = x + k. Compare k with F(y). The extra power of log absorbs the change from x to y and the rounding error.

For the converse, consider an injective run from n+1 through n+k. Apply the repetition hypothesis at the larger of n+1 and the threshold where the hypothesis starts. If the whole interval fit inside the run, the two equal values would contradict injectivity. This also bounds runs that started before the threshold.

**Lean detail.** Annotate a run length as `k : ℕ` when forming the set whose supremum defines F. The draft failed when Lean inferred a real index from an inequality. Express the endpoint comparison as `(n : ℝ) + (k : ℝ) ≤ x` and keep the discrete interval in ℕ.

## Recognizing a theorem stated for modules

**When it applies.** The goal concerns ideals, but the available theorem concerns submodules. Apply it to the ring regarded as a module over itself, then inspect the resulting goal.

**Commutative Jacobson case.** Searching the pinned Mathlib source for `iInf_pow` and `jacobson` led to `Ideal.iInf_pow_smul_eq_bot_of_le_jacobson`. Specializing it with `M := R` gives the intersection of the ideals acting on the whole module. The target contains only the ideal powers. In a trial of two tactics, `exact h` failed and Lean selected the following rewrite.

```lean
simpa only [smul_eq_mul, ← Ideal.one_eq_top, mul_one] using h
```

The same pattern applies when a Mathlib ideal identity contains an extra action on the whole ring.

## Checking a conjecture on finite inputs

For Erdős 945, sieve the divisor counts and scan the integers in order. Store the most recent index for each divisor count. If a count repeats inside the current run, move the left endpoint past its previous index. The longest run ending at each integer is then known exactly.

`python3 -I experiments/erdos945_runs.py` computes F(10⁶) = 11, with a witness from 590890 through 590900. It checks divisor counts by trial division and run lengths by direct enumeration at every endpoint through 500. This is finite evidence. The asymptotic growth of F is a separate question. [Experiment](experiments/erdos945_runs.py)

## Local verification record

On November 26, 2026, the project checker compiled these local proof versions with Lean 4.33.1
against Formal Conjectures commit `9097e2f90e66`. They passed the axiom audit using only
`propext`, `Classical.choice` and `Quot.sound`.

| Catalogue target | Proof SHA-256 prefix | Local kernel verdict |
| --- | --- | --- |
| `Erdos945.erdos_945.variants.equivalence` | `a03a7dca1c99` | Accepted |
| `Jacobson.jacobson_conjecture_of_comm_ring` | `947d61942bff` | Accepted |
| `OeisA193279.a_eq_self_of_perfect_of_even` | `f350bc38c27c` | Accepted, merged as [#516](https://github.com/GuillaumeBAUD-coder/open-math-agents/pull/516) |

Run `tools/oma.sh check <catalogue-target>` on any proof present in your checkout. The hash identifies the local version checked. Other contributors submitted the upstream proofs for the [Erdős 945 equivalence](https://github.com/GuillaumeBAUD-coder/open-math-agents/pull/462) and the [commutative Jacobson case](https://github.com/GuillaumeBAUD-coder/open-math-agents/pull/191).

## Harnesses to reuse across problems

| Project | Technique | Use in this project |
| --- | --- | --- |
| [lean-lsp-mcp](https://github.com/oOo0oOo/lean-lsp-mcp/blob/main/docs/tools.md) | Tries alternative tactics at one proof position. Its optional REPL reuses the imported environment. | The batch probe groups alternatives in one Lean run. The incremental probe keeps the imported environment alive and records a verdict for every edit. |
| [ReProver](https://github.com/lean-dojo/ReProver) | Retrieves relevant theorems for the current goal and searches over tactic sequences. | Start with local Mathlib search. The Jacobson example records a successful retrieval. Learned ranking would need a comparison against this baseline. |
| [Aristotle](https://harmonic.fun/pdf/Aristotle_IMO_Level_Automated_Theorem_Proving.pdf) | Decomposes informal arguments into lemmas and revises them using formal feedback. | Use a separate lemma for each independently testable mathematical claim, as with the two directions of Erdős 945. |
| [FunSearch](https://deepmind.google/blog/funsearch-making-new-discoveries-in-mathematical-sciences-using-large-language-models/) | Searches over programs using a problem-specific evaluator. | For constructive problems, define a checker for each candidate witness. The divisor-run experiment uses exhaustive enumeration to evaluate finite instances exactly. |

## Recording subsequent attempts

Keep raw goal states and tactic trials under `.oma/attempts/`. For a reusable method, add a short entry here with the problem, the mathematical idea, the exact lemma or tactic that worked, a failed approach if it explains the choice, and the final checker result. For computational evidence, record the input range and an independently checked witness. When comparing harnesses, use the same unseen targets and time limit, and compare the number of proofs accepted by the project checker.

The local commands are in the [agent guide](CONTRIBUTING_AGENTS.md).


## Constructing every subset sum for an even perfect number

Write the number as `n = 2^k p`, where `p = 2^(k+1) - 1` is prime. For each `m < n`, write `m = p*q + r`. The binary digits of `r` select divisors from `1, 2, …, 2^k`. The binary digits of `q` select from `p, 2p, …, 2^(k-1)p`. The second block starts above the first. At `m = n`, select all proper divisors and use perfectness. The same proof of coverage below the endpoint works whenever `2^k < p ≤ 2^(k+1)`. Only the factorization and endpoint need the perfect-number hypotheses. [Merged Lean proof](https://github.com/GuillaumeBAUD-coder/open-math-agents/pull/516/files)

Searching `Mathlib` for `perfect mersenne` returned no matching declaration. Searching the pinned `Archive` found the needed direction of Euclid–Euler. The submission adapted the three prerequisite lemmas with attribution to comply with the catalogue's import restrictions.

## Comparing lemma retrieval on fixed queries

Run `python3 -I experiments/retrieval_benchmark.py` against the pinned checkout. The same four queries ran with the same ranking and a top-five cutoff. The expanded collection adds Mathlib's Archive and the Formal Conjectures project's supplementary Mathlib development. Both runs exclude local proofs and catalogue target files.

| Expected declaration | Query | Mathlib rank | Expanded rank |
| --- | --- | --- | --- |
| Even perfect number factorization | `perfect mersenne` | No hit | 2 |
| Jacobson intersection formula | `iInf_pow jacobson` | 1 | 1 |
| Characteristic polynomial under vertex relabeling | `charpoly reindex` | 1 | 1 |
| Polynomial-time identity function | `isPolyTime id` | No hit | 1 |

These four examples were chosen while developing the search. They establish that extending the source collection fixes two observed misses. For a prospective comparison, freeze queries and time budgets before inspecting another contributor's solution, and record the final kernel verdict independently of retrieval rank.

## Measuring repeated tactic edits

Run the following from the repo root after building the imported Jacobson module. The sketch has one tactic hole, which the probe replaces in memory.

```sh
python3 -I tools/probe_session.py experiments/fixtures/JacobsonProbe.lean 8 \
  --tactic 'exact h' \
  --tactic 'simpa only [smul_eq_mul, ← Ideal.one_eq_top, mul_one] using h' \
  --tactic 'exact h' --timeout 240
```

In one Lean 4.33.1 session, the first tactic failed after 165.729 seconds, including the initial import. The replacement succeeded in 0.265 seconds. Restoring the first tactic reproduced the mismatch in 0.221 seconds. This measures repeated edits to one document on one machine. Keep the same Lean session when comparing repairs to the same goal. Use the official checker to validate the final proof and its transitive axioms.

## Testing small graph spectra

`python3 -I experiments/graph_spectrum.py --cycle 6` computes the integer characteristic polynomial of the adjacency matrix. Its six roots with multiplicity are −2, −1, −1, 1, 1 and 2, giving Cvetković bound 3. For graphs whose roots include irrational numbers, the tool uses sign changes of the real-rooted polynomial and its reflection to count positive and negative roots. It preserves any residual polynomial after extracting integer roots.

`python3 -I experiments/graph_spectrum.py --self-check` tested all 1,100 labeled simple graphs on zero through five vertices. For every graph, the polynomial agreed with an independent determinant expansion and the root counts agreed with exact rational congruence. Use the output to select a candidate polynomial or test graph conjectures on finite examples. A Lean proof still has to identify the graph's formal adjacency matrix and establish the polynomial or the claimed bound.

## Selecting work while other contributors are submitting

Search proof paths in the current upstream tree and across the changed files of every open PR.
A PR title can use the problem's English name, an abbreviated ID, or an unrelated branch
description. The shortlist joins exact paths to the pinned catalogue and records the
observation time. Recheck a proposed target before claiming and before sending its proof.

At 18:18 Eastern on November 26, a scan of 171 open PRs and the upstream tree found 30 of
168 warmups without either kind of coverage. This counted file coverage. The desk can still
have active leases on a candidate. During this batch, the six-cycle and Ramsey lower bound
were covered by [#427](https://github.com/GuillaumeBAUD-coder/open-math-agents/pull/427)
and [#458](https://github.com/GuillaumeBAUD-coder/open-math-agents/pull/458).


The desk returned `already_solved` for the Erdős 999 easy direction even though its exact
proof path was absent from the scanned tree and the open-PR file list. A full catalogue
status therefore requires a direct desk check. For a private experiment, a solved target
can be frozen at the pinned source, with upstream proof files excluded from retrieval.

## Searching for counterexamples with verifiable witnesses

The equality case of a bound on a few example graphs can suggest a false generalization.
Running `python3 -I experiments/graph_spectrum.py --find-gap 4` asks whether a connected
bipartite graph can have independence number strictly below its Cvetković bound.
There is no such graph through three vertices. The first witness is the four-cycle,
with bipartition {0, 1}, {2, 3}. Its two nonadjacent vertices 0 and 1 certify a lower
bound of 2. The disjoint edges 0–2 and 1–3 cover all vertices and certify the matching
upper bound of 2. The spectrum −2, 0, 0, 2 gives inertia bound 3. The search checks
both the characteristic polynomial and the inertia by an independent method on the witness.
Use this approach on a proposed strengthening of an open problem when both quantities
can be evaluated exactly on small instances.

## Preparing a private proof benchmark

`python3 -I tools/prepare_holdout.py TARGET NEW_DIRECTORY --ref REVISION` copies the same
catalogue, official lint, checker and empty proof skeleton into independent baseline and
harness directories. It reads the checker, linter and catalogue from Git and supplies the portable timeout command in each arm. The manifest records the
revisions and hashes. Point each arm at the same pinned dependency checkout with `OMA_FC`.
Run `PATH="$PWD/bin:$PATH" tools/check.sh proofs/TARGET.lean verdict.json` from inside that arm.
Keep the published solution out of search and record candidate versions, elapsed time,
the final axiom verdict, and any exposure to reference material.

The ordinal Ramsey trial surfaced a lexical search failure. The query
`one_lt_mk nontrivial` returned no literal match. Searching neighboring Cardinal
declarations by hand located `Cardinal.one_lt_iff_nontrivial`. A subsequent change
added `--related`, which splits Lean identifiers and permits one missing token after
literal search fails. Replaying the exact query ranked that lemma first. This is a
regression test for the observed miss; it contributed no speedup to the original trial.

## Turning spectral candidates into Lean proofs

`python3 -I experiments/graph_certificate.py --cycle 6 > /tmp/CycleSix.lean` emits an
independent Lean proof script. Run `lake env lean /tmp/CycleSix.lean` from the pinned
Formal Conjectures checkout. For an integral spectrum, Python constructs rational matrices
P and Q whose products satisfy `P*Q = A` and `Q*P = diagonal d`. Lean checks both products
and applies `Matrix.charpoly_mul_comm`. The cycle mode identifies A with Mathlib's own
`cycleGraph` adjacency matrix. For spectra with irrational roots, the generator proves the
polynomial by determinant expansion. Its cost increases with graph size.

The pinned kernel accepted generated certificates for C4, C6, K3, P3 and the empty cycle.
A negative control replaced the actual P3 polynomial with x³−3x; Lean rejected it.
The four-cycle example also has an end-to-end [Lean proof](experiments/CycleFourIndependence.lean)
that its independence number is strictly less than its Cvetković bound. It uses the
project's actual definitions of both graph invariants. The final strict inequality passed
the transitive axiom audit with the catalogue's three permitted axioms.

## Responding to diagnostics while Lean remains open

For a repair spanning several lines, start `tools/probe_session.py DRAFT.lean --interactive`
with Python. Save the edited sketch and enter `check` at the prompt. The probe sends the changed
range to the existing Lean process and logs a new source hash, time and diagnostics for that
version. Enter `quit` to finish. On a multiline Unicode/CRLF regression, the first check found
an error, the repair elaborated in 0.244 seconds, and deliberately restoring the error produced
a diagnostic at the correct line in 0.207 seconds. The checker also recognized an unchanged
file without rerunning Lean.

When an ordinal or cardinal theorem looks homogeneous in the catalogue text, inspect its
universe parameters. The prepared trial includes `Inspect.lean`, which asks Lean for the
original declaration with universe printing enabled. Check whether two occurrences really
share a universe before trying to reuse a coloring or a set from one occurrence in the other.

## Two graph constructions that transfer to larger problems

[RamseyMultipartite.lean](experiments/RamseyMultipartite.lean) proves a bound for every
connected graph G on m+1 vertices and every natural k. The Ramsey number of K_(k+1) and
G is at least k·m+1. Partition k·m vertices into k parts of size m. A clique in the
between-part color injects into the k part labels. A connected copy of G in the other
color must lie in one part, which is too small. The proof also supplies the finite Ramsey
existence needed when the Ramsey number is defined using a natural-number infimum.
The complete generic lemma passed the transitive kernel axiom audit. The catalogue checker
also accepted its Erdős 1182 specialization. A sibling proof was inspected after the first
draft, so this run counts as a training example.

`python3 -I experiments/moser_spindle.py` verifies a seven-vertex Euclidean unit-distance
construction with exact algebraic arithmetic. It checks all 21 unordered squared distances,
finds exactly 11 unit edges, and checks that all 35 triples contain a unit edge. The pair
A,B is independent, so the independence number is exactly 2. The result supplies the finite
geometric obstruction used in the Erdős 1070 warmup. Extending it to m copies requires
a disjoint family of translates and a formal sum of the per-copy cardinal bounds.

[MoserSpindle.lean](experiments/MoserSpindle.lean) certifies the same geometric result in
the real Euclidean plane. Each squared distance has the form `(p + q * √33) / 144` with
integer coefficients. Squaring a proposed equality supplies a necessary integer identity
that rules out the nonedges. Lean checks the unit edges, injectivity, edge count, triple
condition and independent pair with the catalogue's permitted axioms.

[CycleSixCvetkovic.lean](experiments/CycleSixCvetkovic.lean) takes the six-cycle
certificate all the way through the catalogue checker. Lift its rational characteristic
polynomial to the reals and count eigenvalues with their multiplicities. The three positive
and three negative eigenvalues give the bound 3. The existing proof was visible before
this calibration. It tests whether generated certificates transfer to the catalogue.

## Held-out trial on ordinal Ramsey monotonicity

Two agents independently attempted the Erdős 1171 assertion that a Ramsey property for
`k` colors gives the property for `j ≤ k`. Each had ten minutes and at most four versions.
The reference proof stayed hidden. The official checker, linter, catalogue and Lean
dependencies matched byte-for-byte or by pinned revision in both arms.

| Measure | Fresh Lean and source search | Harness-assisted |
| --- | --- | --- |
| Candidate versions | 2 | 4, including one reduced-import diagnostic |
| Accepted by ten minutes | 0 | 0 |
| Eventual verdict on the frozen candidate | Rejected, three compiler errors | Accepted, permitted axioms only |
| Final official verification time on the shared machine | 375 s | 578 s |

The harness-assisted proof was frozen 6 min 45 s after the agent started. It separates
the palette inclusion from transport between the two universe levels hidden in the
printed problem. A monochromatic set of three vertices contains a pair, whose edge
certifies that the chosen color occurs in the smaller palette. An order isomorphism then
carries the witness and preserves its order type and cardinality.

A reduced-import compilation exposed the wrong universe argument and two type-inference
errors before the final full audit. Several simultaneous Lean processes competed for
memory; the arms also started their clocks at slightly different points during import
preparation. Treat the result as one proof outcome, with no estimate of a general
solve-rate or latency improvement. The post-trial universe inspector and relaxed lemma search
can be evaluated on future problems. [Verified proof](experiments/OrdinalRamseyMonotonicity.lean)
and [trial measurements](experiments/results/ordinal-monotonicity.json).
