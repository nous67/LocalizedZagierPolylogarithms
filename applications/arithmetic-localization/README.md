# Arithmetic localization on the S-unit equation

[Preprint](paper/Arithmetic-Localization.pdf) · [Lean](Lean/) · [Finite check](checks/check_rank.py) · [Project](../../README.md)

At a finite prime, the valuations $u$ of $x$ and $v$ of $1-x$ obey $uv(u-v)=0$. The paper asks whether these cubics generate **all** polynomial relations of bounded degree on a restricted set of arithmetic points once the prime cutoff is large. Its matrix version allows coefficients depending on the archimedean point.

## What the Lean proofs establish

| Paper | Checked result |
| --- | --- |
| §1, the candidate ideal | [ArithmeticLocalization.lean](Lean/ArithmeticLocalization.lean) proves `mem_relations_iff` in all degrees. Vanishing on the full product of the three allowed lines, with other coordinates free, is exactly membership in the generated ideal. |
| §2, passing from small faces to the product | [LocalizationTransfer.lean](Lean/LocalizationTransfer.lean) proves a finite-difference argument. A sum of functions involving at most $n$ coordinates each is determined by suitable faces on at most $n$ coordinates. The outside assignment may vary between faces. |
| §2, interpolation | [LocalizationGrid.lean](Lean/LocalizationGrid.lean) checks substitution into a polynomial of bounded degree and interpolation along lines. `Reach` records what follows from $n+1$ distinct samples. Extrapolated points need not solve the original arithmetic equation. |
| Theorem 1.1 at a fixed cutoff | [LocalizationCriterion.lean](Lean/LocalizationCriterion.lean) proves `exact_of_grids` and the two directions of `criterion`. The latter requires a degree-one logarithm model, the sample identities, surjectivity on the local locus and a construction of covering grids when the archimedean test passes. |
| §9, matrix restriction | [MatrixTransfer.lean](Lean/MatrixTransfer.lean) uses the original [finite decomposition](../../localized-polylogarithms/Lean/FiniteANOVATransfer.lean) and [marginal estimates](../../localized-polylogarithms/Lean/MarginalControl.lean). `gridOfMarginals` constructs the restriction property from positive corrected masses, conditional counts, a comparison error and a lower bound on the **sum** of row kernels. |
| Theorem 10.3, descent | [SimultaneousCycles.lean](Lean/SimultaneousCycles.lean) proves that real spanning of pure period targets gives surjectivity on rational simultaneous cycles. It uses flatness for the kernel of the combined boundary and faithful flatness for the final descent. It requires injective real boundary and regulator coordinates and a comparison on rational cycles. |

## What still needs review or formalization

The main gap is the passage from a number field and a sufficiently large cutoff to the data for `criterion`. In particular, prove the continuum lower bound of Proposition 3.1, the factor laws and uniform conditional count of Propositions 5.1–5.2, and the common grid of Theorem 2.1. Establish the height and window bounds and verify that the prescribed factors cover the required faces. One outside assignment must work over an entire face.

The period independence and spanning in §10, the identifications of the boundary and regulator coordinates, and the concrete arithmetic applications in §§11–12 also need proofs. The descent theorem isolates the last implication without assuming a rational choice of the real coefficients.

## An independent check of §13

The supplied PDF refers to a script which was absent from that delivery. [This reconstruction](checks/check_rank.py) enumerates reduced arguments with the strict window and height bound 20,000. It uses integer arithmetic and packed elimination modulo 31. Run `python3 -I applications/arithmetic-localization/checks/check_rank.py` from the repository root.

| Field | Prime ideals at cutoff 19 | Arguments | Monomials through degree 3 | Rank modulo 31 |
| --- | ---: | ---: | ---: | ---: |
| $\mathbb Q$ | 8 | 1,815 | 969 | 961 |
| $\mathbb Q(i)$ | 8 | 1,253 | 969 | 961 |

The eight independent cubics give the upper bound 961. A nonzero minor modulo 31 gives the matching lower bound over characteristic zero. This verifies the finite scalar examples in Python. The uniform assertion as the cutoff grows requires the analytic argument.
