# Localized polylogarithms over number fields

**Main result · Zagier’s determinant formula with localized arguments**

[Read the main preprint](MainProof.pdf) · [Lean proof](localized-polylogarithms/Lean/SourceZagier.lean) · [Review the hypotheses](localized-polylogarithms/REVIEW.md) · [Reproduce the checks](#verification)

George Huo and Yusuf Sheikh study the following question. Can the arguments in a polylogarithmic formula for a number field’s zeta value all lie arbitrarily close to $1/2$, simultaneously under every embedding?

The main preprint gives a construction for every number field $F$ and every integer $n \ge 2$, assuming the stated regulator and cycle comparison inputs. For $d=[F:\mathbb Q]$, let $m$ count the complex places and, when $n$ is odd, the real places as well. The construction produces $m$ integral cycles. Their classical polylogarithm periods form a matrix $M$ with

$$
\zeta_F(n)=q\,\frac{\pi^{n(d-m)}}{\sqrt{|\operatorname{disc}(F)|}}\det M,
\qquad q\in\mathbb Q^\times.
$$

The localization argument separates periods from boundary relations by restricting functions on a finite product to solutions of an arithmetic equation. That argument also underlies a [second result on formal depth over number fields](localized-polylogarithms/README.md), with additional hypotheses.

## Reviewing Zagier’s formula

1. Read Theorem 1.1 and the regulator conventions in [§§1–2 of the main paper](MainProof.pdf).
2. Inspect [the all-weight deduction](localized-polylogarithms/Lean/SourceZagier.lean) and [the comparison on cycles](localized-polylogarithms/CycleComparison.lean). The [Lean guide](localized-polylogarithms/LEAN.md) links the recorded signatures to the source.
3. Check how §9 supplies the inputs. The [review guide](localized-polylogarithms/REVIEW.md) and [alignment notes](localized-polylogarithms/Lean/ALIGNMENT.md) identify where mathematical judgment is still needed.

Lean checks implications with explicit hypotheses. A successful kernel replay leaves the identification of those hypotheses with published mathematics open to review.

## Applications and related results

The four research drafts below have **partial Lean formalizations**. Each guide separates the proved statements from additional inputs. The modules use the same pinned toolchain and leave the original proof package intact.

| Preprint | Relationship to the main result | Lean and review notes |
| --- | --- | --- |
| [A higher Kronecker limit formula](applications/higher-kronecker/paper/Higher-Kronecker.pdf) | Applies the main localized basis theorem to one special regulator vector over the Hilbert class field. | [Character descent and the formula](applications/higher-kronecker/) |
| [Arithmetic localization on the S-unit equation](applications/arithmetic-localization/paper/Arithmetic-Localization.pdf) | Extends the product argument to polynomial relations at a common prime cutoff and proposes simultaneous representatives. | [Cubic ideal, transfer and cycles](applications/arithmetic-localization/) |
| [Integral depth one with a common prime cutoff](applications/common-prime-cutoff/paper/Common-Prime-Cutoff.pdf) | Uses the same restriction method to test motivic generation over localizations of the integers. | [Valuations, rank and generation](applications/common-prime-cutoff/) |
| [Artin L-values from one Galois orbit](applications/artin-regulators/paper/Artin-Regulators.pdf) | Separates character blocks. The common sum in weights 2–4 uses a separate argument. The localized finite-range version uses arithmetic localization. | [Orbits, squares and the quintic](applications/artin-regulators/) |

[How the modules fit together and how to add a result](applications/README.md)

## Verification

Run from the repository root. For a quick integrity check and the finite experiments, use Bash, a SHA-256 utility and Python 3.11 or later.

```bash
(cd localized-polylogarithms && bash verify.sh --records)
python3 applications/verify.py --records --examples
```

For full verification, install Git and [elan](https://github.com/leanprover/elan). The project pins Lean and Mathlib 4.24.0. The first command builds the main project, checks dependencies, replays its declarations and checks the three supplements. The second builds the applications in a temporary directory and replays the combined family over Mathlib. It also runs the finite experiments.

```bash
(cd localized-polylogarithms && bash verify.sh --full)
python3 applications/verify.py --full
```

## Editions and provenance

[MainProof.pdf](MainProof.pdf) is the joint manuscript. The [original verification package](localized-polylogarithms/) includes its own [reference edition](localized-polylogarithms/Paper/Huo-Localized-Polylogarithms.pdf), [source](localized-polylogarithms/Paper/main.tex) and [Hodge note](localized-polylogarithms/Paper/Hodge-Identification.pdf). The earlier [preprint](Huo-Preprint.pdf) and [overview](README.pdf) remain available at their original paths.

The project used AI agents extensively. The original repository credits Opus 5.5, Fable 5.2 and GPT Astra 6.3. The companion Lean developments and review notes are also AI-assisted. Independent review is welcome. Please identify the paper, statement and commit when reporting a discrepancy.
