# Localized polylogarithm symbols over number fields

**George Huo** · Preprint, 15 December 2026 · Developed with extensive assistance from GPT

[Read the paper](Paper/Huo-Localized-Polylogarithms.pdf) · [Review the hypotheses](REVIEW.md) · [Lean quickstart](LEAN.md) · [Check the Hodge identification](Paper/Hodge-Identification.pdf) · [Inspect the Lean statements](Lean/statements.txt)

Can the arguments of the classical polylogarithms in a zeta determinant all be chosen arbitrarily close to $1/2$, simultaneously under every embedding of a number field?

My argument restricts the symbols to just such a neighborhood. I write $x$ and $1-x$ as quotients of products. A tensor of bounded length can see only a bounded number of individual factors after expansion, while the period can depend on the whole product. The restriction theorem in Sections 4 and 5 uses that distinction to separate the period from the boundary.

## Results and scope

| Statement | What the deduction gives | External input |
| --- | --- | --- |
| Theorem 1.1 | Zagier's determinant formula for every number field in weights $n\geq 2$, with integral cycles supported in the chosen neighborhood | A regulator lattice and comparison data. Section 2 distinguishes rationality on each cycle from a uniform denominator. |
| Theorem 1.2 | Simultaneous generation in any finite range of weights, classical span, and the formal depth criteria of [Charlton, Matveiakin, Radchenko and Rudenko](https://arxiv.org/abs/2411.15071v2), Conjectures 42 and 44, over number fields | Proposition 3.7 reduces the argument to a bound on the full primitive kernel and a scalar period test. |

**Status.** I'm fairly confident in the arguments for both results over number fields. Lean checks the deductions from explicit hypotheses. Section 9 explains how I use the cited results to supply those hypotheses. I welcome independent review, especially of the regulator normalization, the bound on the full primitive kernel and the scalar Hodge period. The depth result concerns the formal coalgebra of Charlton, Matveiakin, Radchenko and Rudenko.

## Where to start

1. Read the statements on pages 2–3 and the eleven inputs in Table 1 on page 54. Compare them with the last signature in [statements.txt](Lean/statements.txt) and the proof of [`NumberFieldAudit.full_results`](Lean/SourceFullResults.lean).
2. For the determinant alone, start with [SourceZagier.lean](Lean/SourceZagier.lean) and [CycleComparison.lean](CycleComparison.lean). For depth, start with [DepthFromTwoTests.lean](DepthFromTwoTests.lean) and [HodgeDescent.lean](HodgeDescent.lean).
3. Use the [review guide](REVIEW.md) for individual source comparisons. Please report a gap or a successful check in an issue with the relevant theorem, citation and commit.

## Run the checks

Run these from the repository root. The first two commands require Bash, Python 3.9 or later and a SHA-256 utility. They check the saved records and the finite coefficient calculation without starting Lean.

```bash
bash verify.sh --records
python3 scripts/coefficients.py
```

For a build, theorem signature comparison, dependency checks, kernel replay and all three additional Lean files, install Git and [elan](https://github.com/leanprover/elan), then run

```bash
bash verify.sh --full
```

The project pins Lean and Mathlib 4.24.0. A first build needs access to the pinned packages or a populated cache and enough disk space for Mathlib. See the [project instructions](Lean/README.md).

The [recorded replay](Lean/kernel-check.txt) covers 14,015 distinct safe declarations across 948 local modules. It excludes 30 unsafe or partial compiler entries. The separately checked files have 23 axiom reports in total. See the logs for [CycleComparison](Checks/CycleComparison.txt), [DepthFromTwoTests](Checks/DepthFromTwoTests.txt) and [HodgeDescent](Checks/HodgeDescent.txt). Mathematical hypotheses appear as theorem parameters, so the axiom lists alone cannot settle them.

## Build the paper

The [manuscript](Paper/main.tex) and [technical note](Paper/Hodge-Identification.tex) each contain their own references. Run XeLaTeX three times on each source or use Tectonic. The following commands run from the repository root.

```bash
(cd Paper && tectonic main.tex && tectonic Hodge-Identification.tex)
python3 scripts/arxiv.py
```

The second command creates a new source ZIP with the paper, the pinned Lean project and the three supplements. It checks the original project manifest and refuses to overwrite an existing archive. The standalone Hodge note is available here as a companion.

## Disclosure

OpenAI's ChatGPT and Codex, including multiple AI agents, generated substantial parts of the mathematical arguments, Lean code and exposition. They also assisted with citation checks and debugging. These checks were part of the same development process. George Huo is the author and is responsible for the claims. Independent mathematical review is invited.
