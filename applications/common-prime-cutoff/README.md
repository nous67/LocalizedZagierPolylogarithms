# Integral depth one with a common prime cutoff

[Preprint](paper/Common-Prime-Cutoff.pdf) · [TeX source](paper/Common-Prime-Cutoff.tex) · [Lean](Lean/) · [Project](../../README.md)

[Dan-Cohen and Corwin, Conjecture 2.3.6](https://arxiv.org/pdf/1811.07364#page=10) asks for a suitable later prime cutoff after any given starting prime and includes odd zeta generators. Theorem 1.1 proposes generation at **every sufficiently large prime cutoff** for fixed degree, using the prime logarithms and classical unipotent polylogarithms alone. The arguments have a polynomial height bound and lie near $1/2$. This is a motivic generation question distinct from a numerical zeta determinant.

## What the Lean proofs establish

| Paper | Checked result |
| --- | --- |
| §3, valuation relations | [CommonPrimeCutoff.lean](Lean/CommonPrimeCutoff.lean) proves `orders_locus` for Mathlib’s rational $p$-adic valuations at actual primes. An expression affine in the second set of variables which vanishes on the cubic locus has zero coefficients. |
| §2, first family of columns | `recover` reads each coefficient of a bracket column using the minimum index of its multiset. Repeated indices in the tail are allowed. [CommonGrid.lean](Lean/CommonGrid.lean) computes the alternating entries and their degree. |
| §§2–3, full rank | [CommonColumns.lean](Lean/CommonColumns.lean) proves `full_rank` for finite lists of the two families (2)–(3), indexed by brackets and by a period row with a multiset tail. It assumes `Covers` for the observations consisting of the constant row and the period rows. |
| Proposition 2.1, passage to generators | `span_of_tests` obtains rational spanning from independent real tests and an upper bound on dimension. [CommonGeneration.lean](Lean/CommonGeneration.lean) proves `generate` by induction on degree, assuming the test maps on each quotient, the dimension and rank bounds, generation in low degrees and decomposability of the kernel. |

The grid hypothesis uses [arithmetic localization](../arithmetic-localization/Lean/LocalizationCriterion.lean). The common proof of [matrix restriction](../arithmetic-localization/Lean/MatrixTransfer.lean) also applies to a single output row.

## What still needs review or formalization

* Identify the concrete motivic algebra and quotient maps, prove the free Lie dimension bound, and construct the tangent tests of Lemma 2.2 with the correct signs and period factors.
* Prove the continuum estimate, the factor laws and the uniform count of Proposition 6.2 with prescribed factors. Construct Proposition 3.1’s grids with the same support for all required choices and establish the height and window bounds. The grid criterion in Lean is at a fixed cutoff.
* Instantiate the real period rows with the specific odd single-valued polylogarithms. Their analytic independence enters the restriction estimate.

## Cutoff 19

The [supplied experiment](paper/verify.py) and [reference output](paper/expected-output.txt) give 729 rational arguments in $(1/4,3/4)$ with denominator at most 361. The ranks in degrees 2, 3 and 4 are 28, 169 and 638. There are eight degree-one prime logarithms. The [check](checks/check_example.py) compares the entire output. This finite example gives no asymptotic threshold.
