# Guide to independent review

[Manuscript](Paper/Huo-Localized-Polylogarithms.pdf) · [Hodge note](Paper/Hodge-Identification.pdf) · [Theorem signatures](Lean/statements.txt)

The main question for review is whether the cited theorems supply compatible instances of the Lean hypotheses for the same number field. A second question is whether the Lean conclusions match the intended mathematical statements. The two applications can be reviewed independently.

## 1. The determinant

**Where full rank enters.** Besser, Buckingham, de Jeu and Roblot [Theorems 2.2 and 4.7, diagram 4.5(2) and Remark 4.8](https://math.univ-lyon1.fr/~roblot/resources/beilinson.pdf) are used for the regulator data and comparison. The finite-generation clause alone does not give the required rank. Sections 4–6 give the argument for full rank.

- Compare the integral cycle group, exterior square convention and factorial with Sections 2.1–2.5, then inspect [SourceZagier](Lean/SourceZagier.lean). In particular, check the power of two relating the regulator coordinates and the volume convention.
- Check the weaker argument in Proposition 2.3 and [CycleComparison](CycleComparison.lean). The determinant needs a denominator for each cycle. A uniform denominator is used for finite generation of the comparison image.
- Test the passage from the product grid to the integral kernel in Sections 4–6 against [DirectRestriction](Lean/DirectRestriction.lean). The [dependency trace summary](Lean/scope-check.txt) distinguishes the direct proof from the separate estimate on paired labels.

The determinant uses classical polylogarithms. The formula in [Kupers, Rudenko and Sierra II, Corollary C](https://arxiv.org/pdf/2608.26392v1#page=2) allows multiple polylogarithms. It is not used to infer Theorem 1.1.

## 2. The formal depth criteria

Compare the conclusions first with [CMRR, Conjectures 42 and 44](https://arxiv.org/pdf/2411.15071v2#page=20). Check the weight-one convention, the projection that removes weight one and the indexing of the iterated truncated cobracket in [SourceTargets](Lean/SourceTargets.lean). The paper works over number fields. It separates the full primitive bound from the much larger kernel of the truncated cut.

| Step | What to check |
| --- | --- |
| Section 9.1 and Table 1 | [KRS I](https://arxiv.org/abs/2606.23863v1), Theorem C and Theorem 7.28, for generation, cuts and the map to formal words. [KRS II](https://arxiv.org/abs/2608.26392v1), Corollary 7.13 and Theorem 5.12, for injectivity and the arithmetic kernel. Both sources are preprints. |
| Proposition 3.7 and Section 9.3 | Compare the image formula in [KRS II, Theorem 5.7(2)](https://arxiv.org/pdf/2608.26392v1#page=33), the rank in [Proposition 5.4](https://arxiv.org/pdf/2608.26392v1#page=31) and injectivity in [Proposition 5.13](https://arxiv.org/pdf/2608.26392v1#page=36) with the restricted kernel in [DepthFromTwoTests](DepthFromTwoTests.lean). |
| Sections 7–8 | Does the simultaneous span yield the required classical classes, depth filtration and associated graded in the specified formal quotient? Check [the classical span](Lean/SourceFullClassical.lean) and [joint theorem](Lean/SourceFullResults.lean). The filtered splitting in Section 8.6 is a separate argument in the paper. |
| Section 9.3 and Appendices A–B | Verify the scalar period with repeated zero labels, the sign of the classical symbol, continuity at normalized specializations and the classical integral. The [technical note](Paper/Hodge-Identification.pdf) explains the choice of normalization. |

### What the extra Hodge file proves

In [HodgeDescent](HodgeDescent.lean), the namespace is `NumberFieldAudit.Scalar`.

- `direct_equations` starts with a period on the formal quotient. An overall nonzero factor may depend on the weight. The relative logarithmic corrections are essential.
- `descent` instead assumes a differential law on affine words that includes continuity. The functional giving the derivative must work for all words of a given weight. The finite exceptional set may depend on the word.
- `depth` needs `Differential`, `ClassicalValue` and `PrimitiveBound`. The last is an independent arithmetic input.
- `joint` replaces the embedding and period premises of the original theorem with the two analytic laws. The nine other premises remain.

For the analytic inputs, compare [CMRR, Proposition 48 and Remark 49](https://arxiv.org/pdf/2411.15071v2#page=23), [Malkin, Theorem 11 and equation (16)](https://arxiv.org/pdf/2003.06521#page=18) and [KRS II, Section 7.1 and Lemma 7.4](https://arxiv.org/pdf/2608.26392v1#page=57). Equality of scalar periods alone is insufficient to identify rational Hodge classes. The scalar argument only needs vanishing on the specified relations.

## Reporting a finding

Include the commit, the paper section or equation, the Lean declaration and any source theorem that bears on the comparison. If you think the argument fails, a precise missing implication, a counterexample, or a narrower statement that survives would be particularly valuable. For a build failure, please include the first error, your system and the Lean version.
