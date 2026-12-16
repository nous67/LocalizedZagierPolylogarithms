# Artin L-values from one Galois orbit

[Preprint](paper/Artin-Regulators.pdf) · [TeX source](paper/Artin-Regulators.tex) · [Lean](Lean/) · [Experiments](paper/expt/) · [Project](../../README.md)

The paper asks for one sum whose translates produce determinant formulas for many representations. It distinguishes a classical sum in weights **2, 3 and 4** with unrestricted support, a conditional localized classical sum across a finite range, and separate all-weight statements for multiple polylogarithms.

## What the Lean proofs establish

| Paper | Checked result |
| --- | --- |
| §§2–3 | [ArtinRegulators.lean](Lean/ArtinRegulators.lean) reconstructs parity-constrained coefficient functions from a projected delta and proves the one-orbit matrix identity. It also proves closure under permutation-character relations for a given multiplicative quotient, and rational rescaling of a nonempty determinant block. |
| Lemmas 4.1 and 4.6 | [ArtinFive.lean](Lean/ArtinFive.lean) derives rational inversion, complement and duplication from (6). [ArtinPresentation.lean](Lean/ArtinPresentation.lean) proves `Presentation.squares` in the rational five-term quotient for every number field, excluding 0 and the square roots of 1. |
| Lemmas 4.5–4.6, return construction | [ArtinReturns.lean](Lean/ArtinReturns.lean) proves an odd return for every algebraic argument other than 1 using the moment argument below. [ArtinSquares.lean](Lean/ArtinSquares.lean) proves rational scaling, the projective step including infinity, the parity argument and the separate eleven-step quintic certificate. |
| Proposition 4.7 | [ArtinCommon.lean](Lean/ArtinCommon.lean) separates the duplication factors 2 and 8. [ArtinThree.lean](Lean/ArtinThree.lean) proves simultaneous lifting for one finite rational sum away from 0 and 1, given individual spanning, the five-term law in weight two, inversion in weights three and four, and duplication in weight four with the stated normalizations. |
| Theorem 1.1 and Corollary 3.2 | [ArtinCycles.lean](Lean/ArtinCycles.lean) formulates the cycle and generator inputs. [ArtinThree.lean](Lean/ArtinThree.lean) applies the three-weight argument to the orbit blocks. [ArtinWindow.lean](Lean/ArtinWindow.lean) gives the finite-range classical block identities for a shared localized sum using [the midpoint theorem](../arithmetic-localization/Midpoint.md) and individual rational generator coordinates. |
| Proposition 7.1 | [ArtinQuintic.lean](Lean/ArtinQuintic.lean) checks the field identities, alternating boundary computation, determinant interval from four enclosures, and a rational basis criterion in dimension two. |

## A rational proof of odd returns

Set $w=(a-1)^{-1}$ and $d=[\mathbb Q(w):\mathbb Q]$. [ArtinMoments.lean](Lean/ArtinMoments.lean) and [ArtinHankel.lean](Lean/ArtinHankel.lean) choose a single rational linear functional $g$ for which the two moment matrices

$
\big(g(vw^{i+j})\big)_{0\le i,j<k},\qquad v\in\{1,w\}
$

are invertible for every $1\le k\le d$. For each matrix separately, choose a functional vanishing on $v,vw,\ldots,vw^{k-2}$ and nonzero on $vw^{k-1}$. Reversing the rows leaves a triangular matrix. Restricting the determinants to rational lines avoids their finitely many exceptional parameters simultaneously.

Start with $A=B=1$. At degree $k$ both elements have leading term $w^k$ modulo lower powers. The moments of $A$ and $wB$ vanish against all powers below $k$. [ArtinRecurrence.lean](Lean/ArtinRecurrence.lean) chooses nonzero rational coefficients in succession to set

$
A'=wB+cA,\qquad B'=A'+eB.
$

Each choice kills the next moment, and invertibility prevents a zero pivot. At degree $d$ the minimal polynomial puts $A'$ in the span of the earlier powers. Its moments force $A'=0$, so the construction ends at that even step. [ArtinWalk.lean](Lean/ArtinWalk.lean) converts the recurrence to the paper's fractional linear steps by tracking a cofinite set of rational parameters. Including the initial step gives length $2d+1$.

This proves the needed return directly. It does not assert the more general polynomial realization of Lemma 4.5 for every square-free polynomial.

## Certificate review

The last assertion in [certify.py](paper/expt/certify.py) checks a wider interval than the strict bounds in Proposition 7.1. Its unrounded rational interval **does** satisfy

$$
8.289591914000 < \det M < 8.289591914001.
$$

The [additional check](checks/check_examples.py) verifies both strict inequalities, rounds the four entries outwards to 15 decimal places and compares them with the Lean hypotheses. Lean proves the displayed bound from those enclosures. The root isolation and series evaluation still run in Python. The original script and [transcript](paper/expt/results.txt) are unchanged.

The numerical experiment suggests $128/2869$. The paper labels this factor conjectural. Reproducing the digits supplies no proof of that rational equality.

## What still needs review or formalization

* Identify the concrete higher symbol spaces with the individual laws in [ArtinThree.lean](Lean/ArtinThree.lean). The rational five-term quotient and its square-spanning property are constructed explicitly.
* Construct the representation and regulator data. Establish the required arithmetic determinant comparisons for permutation characters, the symmetric-group character lattice statement, the simultaneous choice of normalizations and the low-weight surjectivity in Lemma 3.1.
* The integral moving obstruction in §4 and the separate multiple-polylogarithm arguments of §§5–6 remain outside these modules. The finite-range classical formula uses the original regulator comparisons and the rational orbit-generator data.
