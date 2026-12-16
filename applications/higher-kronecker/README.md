# A higher Kronecker limit formula for imaginary quadratic fields

[Preprint](paper/Higher-Kronecker.pdf) · [TeX source](paper/Higher-Kronecker.tex) · [Lean](Lean/) · [Project](../../README.md)

The proposed formula uses a single rational sum of classical symbols over the Hilbert class field. Evaluating it at the embeddings indexed by ideal classes should recover **every** partial zeta value in a fixed weight. The sum can change with the weight.

## What the Lean proofs establish

The formalization follows a short route through the main project’s localized basis. The index `i` means weight $n=i+2$. Read the following proofs in order.

| Step | Checked result |
| --- | --- |
| §2, inverse labels | [KroneckerCharacters.lean](Lean/KroneckerCharacters.lean) proves character orthogonality, injectivity of the finite transform and the translation rule. Evaluating the character at the inverse label makes translation by $g$ multiply the transform by $\chi(g)$. |
| Lemma 2.1, rational descent | [KroneckerVector.lean](Lean/KroneckerVector.lean) proves that the inverse transform of the equivariant ratios has rational coefficients by Galois descent. `Characters.special` constructs the regulator vector from these ratios for a complete list of distinct characters. |
| §3, localized representatives | [HigherKronecker.lean](Lean/HigherKronecker.lean) expands an arbitrary rational class in the localized integral cycle basis. `SumCycle` records its coefficients and the support of each actual cycle. The same coefficients work for every embedding. |
| Theorem 1.1, forward implication | `HigherKronecker.from_zagier` invokes [the original all-weight result](../../localized-polylogarithms/Lean/SourceZagier.lean). It applies the regulator diagram and the given functional equation, including the sign, power of the discriminant and factorial. Supply `Characters.special` for its special-vector hypothesis. |

## What still needs review or formalization

* Construct the imaginary quadratic and Hilbert class field data, the Artin labeling, the character list and a rational generator with the stated action. Check the specialization of Deninger’s ratio law, including equivariance, leading coefficients and regulator normalization. Compare [Burns, de Jeu and Gangl](https://arxiv.org/pdf/1101.5477#page=4) and [Johnson-Leung, Theorem 3.3](https://arxiv.org/pdf/1307.2607#page=11).
* Prove the analytic functional equation in the displayed normalization for the actual partial zeta functions. In Lean these functions at the two relevant values are inputs.
* Instantiate the original project’s `Borel` and `Diagram` data and identify the native cycles with the paper’s allowable sums. [Besser, Buckingham, de Jeu and Roblot, Theorem 4.7](https://arxiv.org/pdf/0707.3682#page=19) gives an injection. The localized basis supplies the spanning step.

This route bypasses the draft’s independent proof of local spanning in §§4–8. It covers the ordinary real formula. The enhanced complex congruence and a uniform denominator bound are outside the claim.
