# A higher Kronecker limit formula for imaginary quadratic fields

[Preprint](paper/Higher-Kronecker.pdf) · [TeX source](paper/Higher-Kronecker.tex) · [Lean](Lean/) · [Project](../../README.md)

The proposed formula uses a single rational sum of classical symbols over the Hilbert class field. Evaluating it at the embeddings indexed by ideal classes should recover **every** partial zeta value in a fixed weight. The [simultaneous version](Lean/KroneckerMellin.lean) uses the same sum for every weight from 2 through a prescribed bound, as in Corollary 11.2 of [Arithmetic Localization](../arithmetic-localization/).

## What the Lean proofs establish

The original one-weight proof uses the main project’s localized basis. The simultaneous proof combines [common integral cycles](../arithmetic-localization/Midpoint.md) with the following character and analytic arguments. The index `i` means weight $n=i+2$. Read the following proofs in order.

| Step | Checked result |
| --- | --- |
| §2, inverse labels | [KroneckerCharacters.lean](Lean/KroneckerCharacters.lean) proves character orthogonality, injectivity of the finite transform and the translation rule. Evaluating the character at the inverse label makes translation by $g$ multiply the transform by $\chi(g)$. |
| Lemma 2.1, rational descent | [KroneckerVector.lean](Lean/KroneckerVector.lean) proves that the inverse transform of the equivariant ratios has rational coefficients by Galois descent. `Characters.special` constructs the regulator vector from these ratios for a complete list of distinct characters. |
| §3, localized representatives | [HigherKronecker.lean](Lean/HigherKronecker.lean) expands an arbitrary rational class in the localized integral cycle basis. `SumCycle` records its coefficients and the support of each actual cycle. The same coefficients work for every embedding. |
| Theorem 1.1, forward implication | `HigherKronecker.from_zagier` invokes [the original all-weight result](../../localized-polylogarithms/Lean/SourceZagier.lean). It applies the regulator diagram and the given functional equation, including the sign, power of the discriminant and factorial. Supply `Characters.special` for its special-vector hypothesis. |
| §2, analytic continuation | [KroneckerTheta.lean](Lean/KroneckerTheta.lean) applies Mathlib's Mellin functional equation. [KroneckerGamma.lean](Lean/KroneckerGamma.lean) differentiates the reciprocal Gamma function at nonpositive integers. The special-value factor in (2) is derived. |
| §2, lattice series | [KroneckerPoisson.lean](Lean/KroneckerPoisson.lean) proves inversion for binary theta functions. [KroneckerSeries.lean](Lean/KroneckerSeries.lean) identifies their Mellin transforms with convergent series at every integer weight at least two. |
| Arithmetic Localization, Corollary 11.2 | [KroneckerWindow.lean](Lean/KroneckerWindow.lean) proves the joint formula given special vectors or character ratios and a functional equation. [KroneckerMellin.lean](Lean/KroneckerMellin.lean) combines the steps in `ordinary_binary` for normalized lattice sums. |

## Which analytic statement is proved?

Write a determinant-one positive binary form in the coordinates

$$
Q(x,y)=\frac{(x+uy)^2}{b}+b y^2,\quad b>0.
$$

The [Gaussian estimates](Lean/KroneckerBounds.lean) and [decay argument](Lean/KroneckerDecay.lean) give continuity and rapid decay of $\theta(t)-1$ on the positive axis at infinity. Applying one-dimensional Poisson summation to the $x$-sum gives a double series whose phase depends on the product of its two indices. Replacing $t$ by $1/t$ exchanges the real Gaussian factors. Absolute summability justifies swapping the indices and gives $\theta(1/t)=t\theta(t)$.

Let $B=\sqrt D/(2\pi)$ and $w$ be the multiplicity. The Mellin transform of $\theta-1$, divided by $w$, yields the completed function. Removing $B^s\Gamma(s)$ defines a continuation $Z$. [Absolute convergence](Lean/KroneckerSummable.lean) and termwise Mellin transformation identify its values at integers $n\ge2$ with

$$
Z(n)=\frac1w\sum_{(x,y)\in\mathbb Z^2\setminus\{0\}}
\left(\frac{\sqrt D}{2}Q(x,y)\right)^{-n}.
$$

In Lean, the zero index contributes zero by the field inverse convention. The derivative in `ordinary_binary` is the real part of the complex derivative of this continuation at $1-n$. The zero there and the derivative of $1/\Gamma$ give the sign and factorials. The theorem uses the lattice parameters, the action on the regulator coordinates and the Galois-equivariant character ratios as data. It supplies one rational sum for all classes and weights with the midpoint, height and prime restrictions.

## What still needs review or formalization

* Construct the imaginary quadratic and Hilbert class field data, the Artin labeling, the character list and a rational generator with the stated action. Check the specialization of Deninger’s ratio law, including equivariance, leading coefficients and regulator normalization. Compare [Burns, de Jeu and Gangl](https://arxiv.org/pdf/1101.5477#page=4) and [Johnson-Leung, Theorem 3.3](https://arxiv.org/pdf/1307.2607#page=11).
* Identify the ideal-class Dirichlet series with the lattice presentation for the corresponding inverse ideal. Supply the binary form, its discriminant normalization and the unit multiplicity. Verify the comparison of the analytic continuations at the derivative points.
* Instantiate the original project’s `Borel` and `Diagram` data and identify the period-kernel convention in weight two with the rational five-term convention. The forward recursive contraction tests are proved in [WindowAllowable.lean](../arithmetic-localization/Lean/WindowAllowable.lean). [Besser, Buckingham, de Jeu and Roblot, Theorem 4.7](https://arxiv.org/pdf/0707.3682#page=19) gives an injection. The localized basis supplies the spanning step.

This route bypasses the draft’s independent proof of local spanning in §§4–8. It covers the ordinary real formula. The enhanced complex congruence and a uniform denominator bound are outside the claim.
