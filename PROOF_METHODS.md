# Proof methods for the problem catalogue

Use a warmup when it tests a technique needed by a harder problem. If a proof stalls on an interval endpoint, try a textbook target that mixes natural and real intervals. If the mathematics is familiar but the relevant Lean theorem is unclear, pick a known special case that should follow from Mathlib. Return to the harder problem when the smaller case yields a usable lemma, rewrite, or counterexample.

The catalogue distinguishes textbook results, finite tests and helper lemmas under `warmup`. Its `known` label covers established research results. A missing proof in this pinned source can already exist in another repository.

## Turning a bound on runs into a local repetition

**When it applies.** One formulation bounds the longest run before an endpoint. The other asks for a repeated value inside every sufficiently late interval.

**Erdős 945.** Let τ count divisors and let F(x) be the longest run of consecutive positive integers up to x with distinct τ values. Given the bound on F, take k to be the integer part of (log x)^(M+1), where M bounds the original exponent. A run of length k starting after the integer part of x ends by y = x + k. Compare k with F(y). The extra power of log absorbs the change from x to y and the rounding error.

For the converse, consider an injective run from n+1 through n+k. Apply the repetition hypothesis at the larger of n+1 and the threshold where the hypothesis starts. If the whole interval fit inside the run, the two equal values would contradict injectivity. This also bounds runs that started before the threshold.

**Lean detail.** Annotate a run length as `k : ℕ` when forming the set whose supremum defines F. The draft failed when Lean inferred a real index from an inequality. Express the endpoint comparison as `(n : ℝ) + (k : ℝ) ≤ x` and keep the discrete interval in ℕ. [Proof](proofs/Erdos945.erdos_945.variants.equivalence.lean)

## Recognizing a theorem stated for modules

**When it applies.** The goal concerns ideals, but the available theorem concerns submodules. Apply it to the ring regarded as a module over itself, then inspect the resulting goal.

**Commutative Jacobson case.** Searching the pinned Mathlib source for `iInf_pow` and `jacobson` led to `Ideal.iInf_pow_smul_eq_bot_of_le_jacobson`. Specializing it with `M := R` gives the intersection of the ideals acting on the whole module. The target contains only the ideal powers. In a trial of two tactics, `exact h` failed and Lean selected the following rewrite.

```lean
simpa only [smul_eq_mul, ← Ideal.one_eq_top, mul_one] using h
```

The same pattern is worth trying when an ideal identity appears in Mathlib with an extra action on the whole ring. [Proof](proofs/Jacobson.jacobson_conjecture_of_comm_ring.lean)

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
