# Arithmetic localization on the S-unit equation

[Preprint](paper/Arithmetic-Localization.pdf) · [Lean](Lean/) · [Counting guide](Counting.md) · [Prime powers](PrimePowers.md) · [Finite check](checks/check_rank.py) · [Project](../../README.md)

At a finite prime, the valuations $u$ of $x$ and $v$ of $1-x$ obey $uv(u-v)=0$. The paper asks whether these cubics generate **all** polynomial relations of bounded degree on a restricted set of arithmetic points once the prime cutoff is large. Its matrix version allows coefficients depending on the archimedean point.

**A shared result for the other papers.** The [midpoint proof of Theorem 10.3](Midpoint.md) gives one rational cycle for a whole tuple of target classes under the original Zagier inputs. Its support can be chosen from a fixed finite set for every sufficiently large cutoff. This bypasses the general polynomial theorem for the midpoint applications.

**Uniform counting.** [Proposition 5.2](Counting.md) and the corresponding [rational count](../common-prime-cutoff/Lean/RationalCount.lean) have a common conditional proof. [Prime assignment and the outside integral](Assignment.md) explains how to derive the §6 estimates from weighted candidates. The initial sieve and the remaining estimates on the full arcs are open.

## What the Lean proofs establish

| Paper | Checked result |
| --- | --- |
| §1, the candidate ideal | [ArithmeticLocalization.lean](Lean/ArithmeticLocalization.lean) proves `mem_relations_iff` in all degrees. Vanishing on the full product of the three allowed lines, with other coordinates free, is exactly membership in the generated ideal. |
| §2, passing from small faces to the product | [LocalizationTransfer.lean](Lean/LocalizationTransfer.lean) proves a finite-difference argument. A sum of functions involving at most $n$ coordinates each is determined by suitable faces on at most $n$ coordinates. The outside assignment may vary between faces. |
| §2, interpolation | [LocalizationGrid.lean](Lean/LocalizationGrid.lean) checks substitution into a polynomial of bounded degree and interpolation along lines. `Reach` records what follows from $n+1$ distinct samples. Extrapolated points need not solve the original arithmetic equation. |
| Theorem 1.1 at a fixed cutoff | [LocalizationCriterion.lean](Lean/LocalizationCriterion.lean) proves `exact_of_grids` and the two directions of `criterion`. The latter requires a degree-one logarithm model, the sample identities, surjectivity on the local locus and a construction of covering grids when the archimedean test passes. |
| §2, balancing and prime directions | [LocalizationBoxes.lean](Lean/LocalizationBoxes.lean) removes the three balancing exponents and then interpolates the original parameters. [LocalizationFaces.lean](Lean/LocalizationFaces.lean) proves that these padded families cover every required face, including free unit coordinates and extra prescribed primes. |
| §4, prime powers | [PrimePowers.md](PrimePowers.md) gives the hypotheses, complete sums and a proof by polynomial division in the original ring of integers. |
| §5, factor laws | [PrepareLaws.lean](Lean/PrepareLaws.lean) constructs an assignment from the uncolored candidates, with simultaneous bounds for all boxes and characters. [LipschitzTransfer.lean](Lean/LipschitzTransfer.lean) controls varying Lipschitz tests. [AssignedDraw.lean](Lean/AssignedDraw.lean) and [SeparatedAtoms.lean](Lean/SeparatedAtoms.lean) give the product atom estimate. |
| §6, Fourier localization | [InverseDraw.lean](Lean/InverseDraw.lean) proves (30) via a finite lattice estimate. [OutsideTheorem.lean](Lean/OutsideTheorem.lean) gives regularity and the uniform outside-integral bound at the original block lengths for the three conditioned blocks. |
| §§7–8, evaluating the count | [FactorCount.lean](Lean/FactorCount.lean) derives the count from explicit estimates. The proof includes [the moment reduction](Lean/SectionMoments.lean), [simultaneous control of centers](Lean/AdmittedPeriods.lean), [uniform singular series estimates](Lean/EulerUniform.lean) and [integration in trace coordinates](Lean/TraceIntegral.lean). |
| §9, transfer from original laws | [CountTransfer.lean](Lean/CountTransfer.lean) constructs the grid from count estimates, cylinder mass ratios, a comparison with the continuum kernel and a quantitative lower bound. |
| §9, matrix restriction | [MatrixTransfer.lean](Lean/MatrixTransfer.lean) uses the original [finite decomposition](../../localized-polylogarithms/Lean/FiniteANOVATransfer.lean) and [marginal estimates](../../localized-polylogarithms/Lean/MarginalControl.lean). `gridOfMarginals` constructs the restriction property from positive corrected masses, conditional counts, a comparison error and a lower bound on the **sum** of row kernels. |
| Theorem 10.3, descent | [SimultaneousCycles.lean](Lean/SimultaneousCycles.lean) proves that real spanning of pure period targets gives surjectivity on rational simultaneous cycles. It uses flatness for the kernel of the combined boundary and faithful flatness for the final descent. It requires injective real boundary and regulator coordinates and a comparison on rational cycles. |
| Theorem 10.3, midpoint windows | [WindowPublished.lean](Lean/WindowPublished.lean) proves simultaneous integral representation up to a single positive multiple. [WindowCutoff.lean](Lean/WindowCutoff.lean) proves the prime restrictions on $x,1-x$ and height exponent one uniformly in the target tuple. See the [proof guide](Midpoint.md) for the separation argument. |
| §11.2, allowability | [WindowAllowable.lean](Lean/WindowAllowable.lean) proves recursive contractibility into lower boundary and period kernels for the actual shared sum. The [Higher Kronecker](../higher-kronecker/) and [Artin](../artin-regulators/) applications use this implication. |

## What still needs review or formalization

* For Theorems 1.1 and 2.1, construct the number-field grids uniformly as the prime set grows. This requires the continuum lower bound in Proposition 3.1, the uncolored candidate construction and transform estimates in Proposition 5.1, and the [remaining inputs to the count and transfer](Counting.md#remaining-work-in-proof-order). Verify the number-field coefficient, height and window bounds in the same construction. The interpolation step needs one fixed outside assignment per face.
* For §10 in arbitrary windows, establish the full matrix restriction and tensor identifications, or extend the separation method beyond the midpoint. The main project's regulator comparison inputs remain explicit.
* The converse contraction criterion and the weight-two comparison with the five-term presentation are open here. The motivic application in §12 has further requirements described in [Common prime cutoff](../common-prime-cutoff/).

## An independent check of §13

The supplied PDF refers to a script which was absent from that delivery. [This reconstruction](checks/check_rank.py) enumerates reduced arguments with the strict window and height bound 20,000. It uses integer arithmetic and packed elimination modulo 31. Run `python3 -I applications/arithmetic-localization/checks/check_rank.py` from the repository root.

| Field | Prime ideals at cutoff 19 | Arguments | Monomials through degree 3 | Rank modulo 31 |
| --- | ---: | ---: | ---: | ---: |
| $\mathbb Q$ | 8 | 1,815 | 969 | 961 |
| $\mathbb Q(i)$ | 8 | 1,253 | 969 | 961 |

The eight independent cubics give the upper bound 961. A nonzero minor modulo 31 gives the matching lower bound over characteristic zero. This verifies the finite scalar examples in Python. The uniform assertion as the cutoff grows requires the analytic argument.
