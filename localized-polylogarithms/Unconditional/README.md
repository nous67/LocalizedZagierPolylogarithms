# Towards an unconditional Zagier determinant

**Status.** The general conjecture remains open in this development. This directory has unconditional proofs in specific fields, a weight-two reduction over every number field and general reductions with explicit hypotheses. It leaves the original Lean project and its toolchain intact.

The original theorem [source_zagier](../Lean/SourceZagier.lean) takes a regulator lattice with the required covolume and a comparison on cycles as arguments. A successful axiom audit of that theorem does not supply those arguments. The same distinction applies to the reductions here.

## The statements being checked

Write $n\ge 2$ for the weight. The project index is $i=n-2$. The determinant has one row for each retained infinite place, so its size $r$ is $r_2$ in even weights and $r_1+r_2$ in odd weights. The goal is an integral cycle in each column with nonzero determinant $V$ and

$$
\zeta_F(n)=q\,\frac{\pi^{n([F:\mathbb Q]-r)}}{\sqrt{|D_F|}}\,V,\qquad
q\in\mathbb Q^\times.
$$

[GlobalValue and WindowValue](Project/ImaginaryReduction.lean) use the repository's recursive integral boundary. GlobalValue allows arbitrary nondegenerate arguments. WindowValue requires every argument at every infinite place to lie within $\min(\eta,1/4)$ of $1/2$. On the window, the matrix uses the original Bernoulli-corrected convergent series.

### Unconditional special values

The declarations below are in [ZagierBridge.Results](Tau/Results.lean). They end in the project's own propositions, extracted from the sources for Lean 4.37.

| Field | Weights | Lean theorem | Conclusion |
|---|---|---|---|
| Every real quadratic field | Even | `real_even` | Localized. This is the empty determinant and includes the nonzero rational special value. |
| Every imaginary quadratic field | Odd, at least three | `imaginary_odd` | Unrestricted. The integral cycle is $6[-1]$. |
| The third cyclotomic field $\mathbb Q(\sqrt{-3})$ | All $n\ge2$ | `eisenstein` | Unrestricted. Use $6[\zeta_3]$ in even weights and $6[-1]$ in odd weights. |
| The same third cyclotomic field | Two | `eisenstein_local` | Localized for every $\eta>0$, with a nonempty determinant. |

The condition on the third cyclotomic field is the standard mathlib typeclass for a cyclotomic extension of the rationals of level three. In all root-of-unity cases, six kills the last unit in the integral tensor boundary. [ProjectComparison](Tau/ProjectComparison.lean) proves the result for the actual recursive boundary and identifies the periods on the closed disc, including the zero logarithmic correction multiplying the weight-one term on the unit circle. In weight two the identification holds on the whole complex plane by inversion.

## What is proved over every number field

* [Leading](Tau/Leading.lean) and [Normalization](Tau/Normalization.lean) prove that the displayed equality for a proposed $V$ is equivalent to $c_F(n)\pi^{(n-1)r}=qV$ for some nonzero rational $q$, where $c_F(n)$ is the leading Taylor coefficient at $1-n$. The order of vanishing and normalization use Tau Ceti's functional equation. The missing information is which determinants occur.
* [RelativeVolume](Tau/RelativeVolume.lean) proves transfer between equal-rank fields when their continued zeta functions differ near $1-n$ by a continuous factor with rational value there. The proof also forces that value to be nonzero. This gives the imaginary quadratic odd-weight case by factoring through the Riemann zeta function.
* [Window](Tau/Window.lean) proves that every element of Tau Ceti's integral pre-Bloch group has a representative in every positive window if there are no real places.
* [Fourfold](Tau/Fourfold.lean) proves that $4c$ has such a representative for **every** class $c$ over **every** number field. No optimality of four is asserted. The new [integral sign argument](Tau/IntegralSigns.lean) uses additivity of the inversion defect to avoid one division by two. After doubling, the positive chambers vanish. The square identity and translation by large integers give the second factor of two.
* [BlochVolume](Tau/BlochVolume.lean) proves exact equivalences in weight two between GlobalValue, WindowValue for any positive radius and LeadingValue. The last asks for a determinant on the actual exterior Bloch group with the required leading coefficient. Fourfold localization multiplies the determinant by $4^{r_2}$. Over totally imaginary fields [LocalizedTwo](Tau/LocalizedTwo.lean) preserves the determinant exactly. None of these equivalences assumes a regulator rank theorem.

## The general reduction

[UpperRank](Project/UpperRank.lean) derives exact rank, injectivity and rational period coordinates by induction from two hypotheses in each weight. The ambient rational vector space must be finite dimensional of dimension at most $r$, and the image of its linear map must contain the period of each individual integral cycle. No chosen additive lifting on cycles is required.

[BaseChange](Project/BaseChange.lean), [ScalarDescent](Project/ScalarDescent.lean) and [PeriodDescent](Project/PeriodDescent.lean) transport the recursive boundary through a field extension and descend rationality of period coordinates from $F(\sqrt{-1})$. The zeta determinant or the volume equality still has to be supplied over the original field.

In [ImaginaryReduction](Project/ImaginaryReduction.lean), `Below k` means that the upper bound and containment hold for every totally imaginary number field in weights 2 through $k+1$.

* For weight $i+2$, `nonvanishing` needs only `Below i` to produce a nonzero integral cycle determinant in every positive window.
* `equivalence` uses `Below (i+1)` to transfer any unrestricted special-value determinant to any positive window. It does not produce that first special-value determinant.
* In [Rank](OpenAI/Rank.lean) and [ModelCover](OpenAI/ModelCover.lean) the OpenAI exact-category model is assembled from the upstream proofs. Its rational group in degree $2i+3$ satisfies the required upper bound on totally imaginary fields. The general field bound in odd degree is only $[F:\mathbb Q]$. The positive even degree groups in this model vanish over number fields. We do not identify these groups with integral Quillen K-theory.

## The concrete weight-two comparison

[CycleSpace](Shared/CycleSpace.lean) is the same Lean source in both external builds. It spans the rationalized pre-Bloch classes of integral weight-two cycles. [SymbolPeriods](Tau/SymbolPeriods.lean) identifies that space with the rational span of the exterior Bloch group and proves compatibility with the project's periods. [SymbolRank](OpenAI/SymbolRank.lean) proves a sufficient rank criterion. A linear map from a subspace of the degree-three model into the rational pre-Bloch group must hit each integral cycle class. Constructing such a map remains open.

The [homology construction](Tau/BarHomology.lean) gives an explicit intermediate map

$$
H_3(\mathrm{GL}_2(F),\mathbb Q)\longrightarrow
\mathbb Q\otimes_\mathbb Z P(F)
$$

using six times the cross-ratio symbol. [Tetrahedron](Tau/Tetrahedron.lean) and [BarCocycle](Tau/BarCocycle.lean) treat repeated vertices. [BarIndependence](Tau/BarIndependence.lean) gives a prism proving independence of the base point. [BarQuotient](Tau/BarQuotient.lean) proves vanishing on fixed-line cycles, computes the Bloch–Wigner evaluation and gives an explicit sufficient homological criterion for the rank bound. The map has target the rational pre-Bloch group. We have not proved that its image is precisely the rational exterior Bloch group or that it descends to OpenAI's stable model.

## What remains

1. In weight two, construct the algebraic comparison or independently bound the rational cycle span. [Stabilization](OpenAI/Stabilization.lean) proves that it suffices to define a map into the degree-three model, show the cross-ratio map kills its kernel and show each cycle class has a preimage under the cross-ratio map. Surjectivity of stabilization is unnecessary. An alternative in [BarQuotient](Tau/BarQuotient.lean) asks for a dimension bound after killing fixed-line classes.
2. Establish the leading-coefficient regulator volume on an actual frame. The all-field equivalence in [BlochVolume](Tau/BlochVolume.lean) allows this to be tackled independently of localization and the algebraic rank question.
3. In higher weights, construct compatible period realizations of the recursive cycles, and prove the required arithmetic volume equality or an independent global determinant formula.
4. Reconcile upstream toolchains for a single kernel-checked end-to-end proof. No compiled Lean object is shared between versions.

The [next proof targets](NEXT.md) give the exact interfaces and the checks needed to connect them. See [REPLAY.md](REPLAY.md) for pinned revisions, the build procedure and how to read the [axiom report](verification.json).
