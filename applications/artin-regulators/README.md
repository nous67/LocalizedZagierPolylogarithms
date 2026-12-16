# Artin L-values from one Galois orbit

[Preprint](paper/Artin-Regulators.pdf) · [TeX source](paper/Artin-Regulators.tex) · [Lean](Lean/) · [Experiments](paper/expt/) · [Project](../../README.md)

The paper asks for one sum whose translates produce determinant formulas for many representations. It distinguishes a classical sum in weights **2, 3 and 4** with unrestricted support, a conditional localized classical sum across a finite range, and separate all-weight statements for multiple polylogarithms.

## What the Lean proofs establish

| Paper | Checked result |
| --- | --- |
| §§2–3 | [ArtinRegulators.lean](Lean/ArtinRegulators.lean) reconstructs parity-constrained coefficient functions from a projected delta and proves the one-orbit matrix identity. It also proves closure under permutation-character relations for a given multiplicative quotient, and rational rescaling of a nonempty determinant block. |
| Lemma 4.6 | [ArtinSquares.lean](Lean/ArtinSquares.lean) proves rational scaling from normalized symbol identities, the projective step including the point at infinity, and the odd-parity argument. Given an odd returning list for each argument, `square_span` proves generation by squares via rational linear functionals. `quintic` proves such a return in eleven steps for **any** root of $a^5=a+1$ in characteristic zero. |
| Proposition 4.7 | [ArtinCommon.lean](Lean/ArtinCommon.lean) proves the correction using the distinct duplication factors 2 and 8, and simultaneous lifting to all three symbol quotients. `squares_of_returns` supplies the square hypothesis from the previous step. |
| Theorem 1.1 and Corollary 3.2 | [ArtinCycles.lean](Lean/ArtinCycles.lean) proves `three_weights` with the low-weight comparison and orbit data as parameters. One common input gives cycles with the prescribed block determinants. Separately, `localized_orbits` uses the [real-to-rational descent](../arithmetic-localization/Lean/SimultaneousCycles.lean) under the stronger simultaneous spanning hypotheses. |
| Proposition 7.1 | [ArtinQuintic.lean](Lean/ArtinQuintic.lean) checks the field identities, alternating boundary computation, determinant interval from four enclosures, and a rational basis criterion in dimension two. |

## Certificate review

The last assertion in [certify.py](paper/expt/certify.py) checks a wider interval than the strict bounds in Proposition 7.1. Its unrounded rational interval **does** satisfy

$$
8.289591914000 < \det M < 8.289591914001.
$$

The [additional check](checks/check_examples.py) verifies both strict inequalities, rounds the four entries outwards to 15 decimal places and compares them with the Lean hypotheses. Lean proves the displayed bound from those enclosures. The root isolation and series evaluation still run in Python. The original script and [transcript](paper/expt/results.txt) are unchanged.

The numerical experiment suggests $128/2869$. The paper labels this factor conjectural. Reproducing the digits supplies no proof of that rational equality.

## What still needs review or formalization

* Construct the odd returning list in general. This includes the Hankel determinant and continuant argument of Lemma 4.5 and the avoidance of exceptional ratios in Lemma 4.6. Derive the normalized symbol identities in the actual rational pre-Bloch presentation.
* Construct the representation and regulator data. Establish the required arithmetic determinant comparisons for permutation characters, the symmetric-group character lattice statement, the simultaneous choice of normalizations and the low-weight surjectivity in Lemma 3.1.
* The integral moving obstruction in §4 and the separate multiple-polylogarithm arguments of §§5–6 remain outside these modules. The arbitrary-range classical conclusion depends on the [additional spanning statement](../arithmetic-localization/).
