# Lean hypotheses for Zagier and Goncharov over number fields

**Review of 15 December 2026 · Conditional result · AI-assisted research draft**

The theorem reviewed is `NumberFieldAudit.full_results` in [SourceFullResults.lean](SourceFullResults.lean). The end of [statements.txt](statements.txt) gives the type printed by Lean. The eleven named premises admit a consistent reading of the cited statements. This comparison checks the claims of the papers against the Lean types. The proofs of the cited results and the construction of the arithmetic objects remain external.

## The key distinction for Zagier

Fix a number field F, let n = j + 2, take A(n) to be integral Quillen K_{2n−1}(F) and use one Beilinson regulator r at all embeddings. For m = r₂ in even weight and m = r₁ + r₂ in odd weight, the two rank assertions have different subjects.

| Rank assertion | Logical role | Where to check |
| --- | --- | --- |
| The rationalized K-group has dimension m. | Assumed in `hb`. | [IntegralBorel](ZagierPublishedIntegral.lean) and BBDR Theorem 2.2 |
| The comparison image has rank m. | Derived in `Zagier`. Finite generation alone would be insufficient. | [ComparisonExists](ZagierPublished.lean), [Zagier](SourceTargets.lean) and BBDR Remark 4.8 |

The comparison theorem refers to a diagram printed inside a conjecture. BBDR Theorem 4.7 explicitly proves commutation of that diagram. Its statement leaves the full-rank assertion open. No assumption about the rank of the comparison image is needed in `hc`.

## One interpretation of all the inputs

Take C = G(F), D = G(ℂ) and c, d their correlators extended by zero on constant lists. Use the full cobracket δ, including its weight-one terms. Take ρ to be the formal realization into the CMRR presentation. The list representing a correlator must agree across all the maps. The two KRS references below are 2026 preprints.

| Input | What the paper supplies or what must be chosen | Assessment |
| --- | --- | --- |
| `hb` | [BBDR Theorem 2.2](https://math.univ-lyon1.fr/~roblot/resources/beilinson.pdf#page=7), (2.3)–(2.4), with [Dupont (7)–(8), (12)](https://arxiv.org/pdf/2109.01702). | Rank, lattice of integral images and ζ_F(n)√abs(D_F) = q π^{n([F:ℚ]−m)} covolume for nonzero rational q. Use real coordinates in odd weight and imaginary coordinates in even weight. |
| `hc` | [BBDR Theorem 4.7 and diagram 4.5(2)](https://math.univ-lyon1.fr/~roblot/resources/beilinson.pdf#page=25). | Lean requests less. The integral cycle quotient maps additively to rationalized K with finitely generated image. The rationalization of the same r gives (n−1)! times the period vector. Lean derives injectivity. |
| `hg` | [KRS I Theorem C.a](https://arxiv.org/pdf/2606.23863v1#page=5). | Generation by the nonconstant correlators of all positive weights. |
| `hd` | [KRS I C.a(4)](https://arxiv.org/pdf/2606.23863v1#page=6) and [the tree description at (15) and Proposition 2.26](https://arxiv.org/pdf/2606.23863v1#page=25). | Only membership in a span is needed. A surviving tree has n distinct unordered edges and omits zero denominators. The signs are immaterial. |
| `hs` | Choose x ∧ y ↦ x ⊗ y − y ⊗ x over ℚ. | This gives s = 1. No extra arithmetic theorem is required. |
| `hcut` | [KRS I Theorem C.b](https://arxiv.org/pdf/2606.23863v1#page=6). | The cyclic splits run from 1 to n−1 on distinct lists, using the same s. The weight-one sum is empty. |
| `hword` | [KRS I Theorem 7.28](https://arxiv.org/pdf/2606.23863v1#page=85) and [CMRR §§2.1–2.3](https://arxiv.org/pdf/2411.15071v2#page=4). | Formal realization preserves the word, including repetitions. Translation and the all-zero relation give zero on constant lists. |
| `hinj` | [KRS II Corollary 7.13](https://arxiv.org/pdf/2608.26392v1#page=62). | The same formal realization is an isomorphism over number fields. Lean needs injectivity. |
| `hk` | [KRS II Theorem 5.12](https://arxiv.org/pdf/2608.26392v1#page=35) and the [identification on p. 62](https://arxiv.org/pdf/2608.26392v1#page=62). | The homogeneous full kernel is isomorphic to rationalized K_{2n−1}(F). Homogeneous generation identifies weight n with the span of length n+1 words. The statement does not require the kernel of the truncated cut. |
| `hσ` | [KRS II §4.4.1](https://arxiv.org/pdf/2608.26392v1#page=30). | Field embeddings act entrywise. Injectivity preserves the convention for constant lists. |
| `hp` | [KRS II §7.1](https://arxiv.org/pdf/2608.26392v1#page=57) and [Lemma 7.4](https://arxiv.org/pdf/2608.26392v1#page=59). | Compose projection to weight n with the real period. One nonzero λₙ works at all embeddings. The argument is −Cor(1,0^{n−1},z) and the value is λₙ(2πi)^{n−1} L♯ₙ(z). Lean only needs n ≥ 4 and 0 < abs(z) < 1. |

## Two source cautions

1. In the ordinary exterior square over ℤ, the weight-two boundary of [2] + [1/2] over ℚ is (−1) ∧ 2. It is nonzero and killed by two. [ZagierInversionTest.lean](ZagierInversionTest.lean) verifies this obstruction to the general symbol inversion sentence on BBDR p. 399. The proof uses analytic period inversion. The citation for `hc` is Theorem 4.7 itself. [SourceConvention.lean](SourceConvention.lean) also transports a compatible finitely generated diagram for a skew bottom pairing. This does not independently prove the published diagram.
2. A ratio (xᵢ−xⱼ)/(yᵢ−yⱼ) is unchanged on reversing its edge. The literal inequality in the proof of [KRS I Proposition 7.5](https://arxiv.org/pdf/2606.23863v1#page=75) needs distinct unordered edges. [SourceRatios.lean](SourceRatios.lean) and [SourceSpanning.lean](SourceSpanning.lean) prove the needed span from the tree support without assuming that inequality for reversed edges.

## Scope of the conclusions

[CMRR §4.3](https://arxiv.org/html/2411.15071v2#S4.SS3) states Conjecture 42 on the full homogeneous space and Conjecture 44 after removing weight one. [SourceFullClassical.lean](SourceFullClassical.lean) covers the first domain. For u ≠ 1 in F×, Li₁(1−u) = −log(u), and log(1) = 0. This supplies weight one without arithmetic assumptions. The second domain uses the projected depth filtration. [SourceFullResults.lean](SourceFullResults.lean) assembles the graded maps over all positive weights. The shuffle quotient with multiplicities and its bracket evaluations implement the target in this project. Identifying that presentation and its structure map with the abstract coLie formulation remains a mathematical interpretation.

This supersedes the description of the two domains on page 4 of the earlier alignment note. The result is restricted to number fields. No theorem for arbitrary fields follows from the citations used here.

## How to verify the scope

Examine [the parameter map](ALIGNMENT.md), [kernel replay](kernel-check.txt), [dependency checks](scope-check.txt) and [the complete theorem signatures](statements.txt). Run `bash reproduce.sh --records` to check the stored records and `bash reproduce.sh` for a build, trace and kernel replay. The replay uses Mathlib as its base. The three standard Lean axioms reported by the checker do not include the eleven arguments of this implication. The arithmetic identifications and their proofs must still be supplied to obtain a closed Lean theorem about the intended objects.
