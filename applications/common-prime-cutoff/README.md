# Integral depth one with a common prime cutoff

[Preprint](paper/Common-Prime-Cutoff.pdf) · [TeX source](paper/Common-Prime-Cutoff.tex) · [Lean](Lean/) · [Counting guide](../arithmetic-localization/Counting.md) · [Project](../../README.md)

[Dan-Cohen and Corwin, Conjecture 2.3.6](https://arxiv.org/pdf/1811.07364#page=10) asks for a suitable later prime cutoff after any given starting prime and includes odd zeta generators. Theorem 1.1 proposes generation at **every sufficiently large prime cutoff** for fixed degree, using the prime logarithms and classical unipotent polylogarithms alone. The arguments have a polynomial height bound and lie near $1/2$. This is a motivic generation question distinct from a numerical zeta determinant.

## What the Lean proofs establish

| Paper | Checked result |
| --- | --- |
| §3, valuation relations | [CommonPrimeCutoff.lean](Lean/CommonPrimeCutoff.lean) proves `orders_locus` for Mathlib’s rational $p$-adic valuations at actual primes. An expression affine in the second set of variables which vanishes on the cubic locus has zero coefficients. |
| §2, first family of columns | `recover` reads each coefficient of a bracket column using the minimum index of its multiset. Repeated indices in the tail are allowed. [CommonGrid.lean](Lean/CommonGrid.lean) computes the alternating entries and their degree. |
| §3, interpolation | [CommonFaces.lean](Lean/CommonFaces.lean) and [CommonPaired.lean](Lean/CommonPaired.lean) prove column independence from two families of translated grids. This argument uses [box interpolation](../arithmetic-localization/Lean/LocalizationBoxes.lean) and works for arbitrary outside valuations. The [earlier proof](Lean/CommonColumns.lean) uses the full cubic locus. |
| §3, admissible triples | [CommonPadding.lean](Lean/CommonPadding.lean) reserves three small primes including 2 if needed. [CommonTriple.lean](Lean/CommonTriple.lean) checks support, parity, coprimality and size. [CommonShifts.lean](Lean/CommonShifts.lean) computes the actual valuations, and [CommonBalanced.lean](Lean/CommonBalanced.lean) supplies the interpolation families. |
| Proposition 3.1, passage to rational samples | [CommonPoints.lean](Lean/CommonPoints.lean) proves the unit conditions and the height after reduction. [CommonProducts.lean](Lean/CommonProducts.lean) evaluates orders at grid solutions. [CommonSolution.lean](Lean/CommonSolution.lean) translates the restriction on solutions of $aA+bB=cC$ to the interpolation argument. |
| §3, asymptotic cutoff | [CommonHeight.lean](Lean/CommonHeight.lean) absorbs the fixed constants and exponential factor into one power of $X$. [CommonPrimes.lean](Lean/CommonPrimes.lean) indexes all primes through $X$ and uses the first $n+3$ primes for balancing. |
| Proposition 6.2, uniform count | [RationalCount.lean](Lean/RationalCount.lean) proves `Count.common` under the shared analytic hypotheses. It checks the integer equation, the factor $Y$ and the [Euler product over rational primes](Lean/RationalEuler.lean). |
| Proposition 2.1, rank and generation | [CommonCutoffRank.lean](Lean/CommonCutoffRank.lean) proves `rank_eventually` and `generate_at`. The latter uses [rational descent](Lean/CommonGrid.lean) and [induction on degree](Lean/CommonGeneration.lean). |

## The remaining counting hypothesis

For fixed $n\ge2$, block length $r$ and constant $C>0$, `rank_eventually` proves that at every sufficiently large integer $X$, `RestrictionAt` implies full column rank on rational points with

$$
0<x<1,\quad |x-1/2|<\eta,\quad
H_{\mathbb Q}(x)\le X^{n(n+1)+r+2}.
$$

Both $x$ and $1-x$ have order zero at primes larger than $X$. The same implication therefore applies at prime cutoffs. The hypothesis in [CommonPrimes.lean](Lean/CommonPrimes.lean) requires a common product grid outside each prescribed set of at most $n+3$ primes. Its third block product must be bounded by $C(X\exp((\log X)^{7/10}))^r$. On that grid, the [restriction in equation (5)](Lean/CommonSolution.lean) must hold for all bounded admissible triples. The formal statement only uses the upper size bound, smoothness, avoidance, a product point and the restriction. It does not require disjoint prime supports across positions.

The [counting argument](../arithmetic-localization/Counting.md) now reduces (23) to the number-field estimates at $F=\mathbb Q$. It works uniformly over the supplied family of triples and prescriptions. The [prime-power estimate](../arithmetic-localization/PrimePowers.md) and [prime assignment and outside-integral proof](../arithmetic-localization/Assignment.md) apply over $\mathbb Q$ as well. To deduce `RestrictionAt`, one must construct the uncolored candidates, verify the remaining Fourier and continuum estimates and instantiate [the matrix transfer](../arithmetic-localization/Lean/CountTransfer.lean) on the common grid.

## Why two placements of a prime suffice

After interpolating away the balancing exponents, place every prescribed prime in the first coefficient. Then move just $i$ to the denominator. Interpolate the original exponents so the two assignments give the same first valuation vector $u$. Their second vectors differ by $u_i e_i$, since the prescribed primes are absent from the product factors. Subtraction isolates $u_i F_i(u)$ on the face. This polynomial has degree at most $n$. On any face missing $i$ take the outside coordinate $u_i=0$. [Finite differences](../arithmetic-localization/Lean/LocalizationTransfer.lean) now give $X_iF_i=0$ identically, hence $F_i=0$. The period rows need only the first placement. This proof permits different tail degrees in the same relation.

## What still needs review or formalization

* Establish `RestrictionAt` uniformly for the period rows in the paper. The threshold for this input may depend on the window.
* Instantiate the odd single-valued polylogarithms and verify their analytic independence in the restriction argument.
* Construct the concrete motivic algebra, graded pieces and quotient maps. Prove the free Lie dimension bound and the tangent evaluations in Lemma 2.2, including signs and periods. Supply the degree-one generators and the kernel condition in `generate_at`.

## Cutoff 19

The [supplied experiment](paper/verify.py) and [reference output](paper/expected-output.txt) give 729 rational arguments in $(1/4,3/4)$ with denominator at most 361. The ranks in degrees 2, 3 and 4 are 28, 169 and 638. There are eight degree-one prime logarithms. The [check](checks/check_example.py) compares the entire output. This finite example gives no asymptotic threshold.
