# Uniform counting for the two cutoff papers

[Arithmetic Localization, Proposition 5.2](paper/Arithmetic-Localization.pdf#page=17) · [Common Prime Cutoff, Proposition 6.2](../common-prime-cutoff/paper/Common-Prime-Cutoff.pdf#page=16) · [Application index](../README.md)

**Status.** Lean proves both counting formulas from explicit analytic and arithmetic inputs. It also proves several of the estimates used to obtain those inputs, including the complete sums at prime powers with residual exponent at least two. The construction of the factor laws and the remaining estimates for those laws are open. Neither full proposition follows yet from the paper's starting data alone.

## What the theorem counts

Let $F$ have degree $d$. Draw three independent blocks of factors with products $A,B,C$. Fix values $w$ on a subset $W$ of the positions, with positive probability. Write $i$ for **all** moving data at cutoff $X_i$, including the forbidden primes, triple, prescribed subset and values. Under the hypotheses below, for each fixed continuous real test $f$ on the compact parameter and position space and each $\varepsilon>0$, there is one threshold after which

$$
\left|Y_i^d\,\mathbb E_i\!\left[
\mathbf 1_{\{aA+bB=cC\}} f\mid m_W=w\right]
-\mathfrak S(a,b,c)\, I_i(f)\right|<\varepsilon
$$

for every $i$ with $X_i$ above that threshold. Both the series and the archimedean term can move with $i$. The threshold can depend on $f$. There is no lower bound on the probability of an individual prescription beyond positivity.

| Start with | What Lean proves |
| --- | --- |
| [Condition.conditional](Lean/UniformConditional.lean) | The displayed statement for all continuous tests, assuming product tests, the Fourier estimates and an identified positive archimedean functional of bounded mass. |
| [CommonPrimeCutoff.Count.common](../common-prime-cutoff/Lean/RationalCount.lean) | Specialization to $F=\mathbb Q$, with the integer equation, scale $Y$ and the Euler product over ordinary primes. [RationalEuler.lean](../common-prime-cutoff/Lean/RationalEuler.lean) checks the correspondence of primes, norms and divisibility. |
| [Frequency.Canonical.uniform](Lean/CanonicalCount.lean) | Product-test estimate for an explicit choice of arcs, in terms of a reference Fourier integral. The constructor `estimates` supplies the abstract [Frequency.Estimates](Lean/UniformCount.lean) required by `Condition.Input`. |
| [gridOfCounts](Lean/CountTransfer.lean) | A finite transfer from estimates on prescribed marginals to the matrix restriction under the continuum lower bound, a comparison of masses and the stated sampling hypotheses. |

[ConditionalDraw.lean](Lean/ConditionalDraw.lean) defines the count as a finite sum divided by the probability of the prescription **before** imposing the equation. [IndependentBlock.lean](Lean/IndependentBlock.lean) proves that this normalization leaves exactly the product law on the free positions. The third coefficient is stored with a minus sign. Both the original triple and the triple after multiplying by prescribed factors must satisfy [MainData.Coeff](../../localized-polylogarithms/Lean/MainData.lean), including pairwise coprimality and divisibility of the product by every prime of norm two.

## How to supply the inputs

Use a single type of indices $i$ that includes every admissible choice. The filter `comap X atTop` expresses uniformity across the fibers, even infinite ones. For each product test, construct [Canonical.Inputs](Lean/CanonicalCount.lean). Here $L=\log X$, $H$ is the trace height in §6 and $B$ denotes the paper's $B_*$.

| Field | Required evidence | Checked tools |
| --- | --- | --- |
| `arithmetic` | A fixed bound $J$ on the original prime support, the roughness and smoothness of prescribed factors, and $N(A_1 A_2 A_3)\le X^{3K}$ for the frozen coefficients. | [PrescribedPrimes.lean](Lean/PrescribedPrimes.lean) derives the support conditions when at most $2n$ prescribed ideals each have $\Omega\le20\log L$ and prime norms in $(\exp\sqrt L,X]$. The product identity is an equality of ideals. |
| `shape` | Choose [the full arcs](Lean/CanonicalArcs.lean) and $Y\ge X^{6K+4}$. | [BlockLength.lean](Lean/BlockLength.lean) proves compatibility with (23) for all sufficiently large block lengths. [CanonicalSeparation.lean](Lean/CanonicalSeparation.lean) supplies disjointness. |
| `grouped` | The [pointwise inverse estimate (30)](Lean/LargeApproximation.lean) at large points, the two product-atom bounds for each of the other blocks and the scale and arithmetic conditions in [GroupLimit.lean](Lean/GroupLimit.lean). | [Lifts.from_pointwise](Lean/GroupLimit.lean) constructs the measurable cover and proves the local square estimates. For $B\ge 3\Delta+2J_1+4$, [OutsideDecay.lean](Lean/OutsideDecay.lean) bounds the omitted contribution by $L^\Delta/\sqrt X+L^{-2}$. |
| `blocks` | Avoidance of the primes of the period and [BlockBounds](Lean/SectionMoments.lean) for each of the three shifted blocks at $H(\beta)\le L^B$. | [ConductorRange.lean](Lean/ConductorRange.lean) restricts the necessary primitive conductors. [WindowMoments.lean](Lean/WindowMoments.lean) supplies the moment estimates from the transform inputs described below. |
| `measurable`, `decay`, `convergence` | A measurable continuous-model term $g_i(\beta)$ bounded by $M(\beta)^3$, with the product of the three discrete principal transforms approaching $g_i(\beta)$ at each fixed $\beta$. The limit is uniform in the moving data. | [TraceIntegral.lean](Lean/TraceIntegral.lean) proves integrability of $M^3$ for $M=C H^{-1/2}$ in the project's trace-dual coordinates, using [HeightIntegral.lean](Lean/HeightIntegral.lean) at real and complex places. [ArcLimits.lean](Lean/ArcLimits.lean) applies dominated convergence to the difference. |

For the final passage to continuous tests, identify $\int g_i=I_i(f)$ by Fourier inversion, supply positivity and a uniform bound on $I_i(1)$, and exhibit a multiplicatively closed family of block tests containing $1$ whose real algebra separates points. [DenseCounts.lean](Lean/DenseCounts.lean) obtains the discrete mass bound from the constant test and applies Stone–Weierstrass. The identification with the draft's surface measure is still required.

## Four proof choices

### Arcs with a longer block

[SignedCount.lean](Lean/SignedCount.lean) uses exact Fourier inversion on the project's torus. At offset $\beta$, the denominator $\mathfrak q$ is selected if some nonzero auxiliary ideal $\mathfrak D$ satisfies

$$
\mathfrak q\mid\mathfrak D(A_1 A_2 A_3),\qquad
N\mathfrak D\,H(\beta)\le L^B.
$$

Each denominator occurs once even when there are many witnesses. Taking $\mathfrak D=\mathfrak q$ gives the entire range $N\mathfrak q\le L^B/H(\beta)$ needed later. [ArcShapes.lean](Lean/ArcShapes.lean) integrates compact sets that may vary with the denominator.

The proof uses the [integer annihilator bound](../../localized-polylogarithms/Lean/TorusSeparation.lean) for a pair of torus points. Its gap condition holds eventually because the denominator norms are at most $L^B X^{3K}$ and the coordinate radii are at most a field constant times $L^B$. With $T^d\ge X$ and $Y=X^{D/d}T^r$, it suffices to take $D\ge0$ and $r\ge d(6K+4)$. This is an **extra choice of block length** for general number fields. The proof covers the application where $r$ is free. It gives no separation result for shorter $r$ satisfying only the original (23).

### Two gcd labels suffice for the large frequencies

[Lifts.from_pointwise](Lean/GroupLimit.lean) supplies `grouped` at the scales of §6. In this argument $A_i$ are the frozen coefficients, $\mathfrak q$ is the exact conductor of a center, $D_i=N\gcd(\mathfrak q,(A_i))$, and $U=L^\Delta$. At a large point outside the full arcs it suffices to find a center and offset with

$$
N\mathfrak q\,H(\beta)\le X^{3K+2},\qquad
|F_1|^2 N\mathfrak q\,H(\beta)\le U D_1.
$$

[OutsideCofactor.lean](Lean/OutsideCofactor.lean) proves that being outside the arcs implies $|F_1|^2\le U/(D_2D_3 L^B)$. [GcdGroups.lean](Lean/GcdGroups.lean) collects all witnesses with the same last two gcd ideals and intersects with this pointwise bound. These sets are measurable even when the witnesses are nonunique.

For each of blocks 2 and 3, [LiftCollision.lean](Lean/LiftCollision.lean) proves that two lifted images over the same torus point agree. The key inequality compares the project's [trace separation](../../localized-polylogarithms/Lean/TraceSeparation.lean) constant with $(2/Y)^d N(A_i) X^{6K+4}$. The latter tends to zero if $N(A_i)\le X^K$ and $Y^d\ge X^{7K+5}$. Using [FiberCount](../../localized-polylogarithms/Lean/FiberCount.lean) and [HitTransport](../../localized-polylogarithms/Lean/HitTransport.lean), [LocalSquares.lean](Lean/LocalSquares.lean) bounds the number of preimages by $D_i$ and proves (31) on each group $E$,

$$
Y^d\int_E |F_i|^2\le U D_i.
$$

The local atom bound used here is $U N(A_i)/Y^d$. The low-frequency calculation in [OutsideEnergy.lean](Lean/OutsideEnergy.lean) uses $UZ/Y^d$, where $Z$ is the scale in the threshold $1/(XZ^2)$ for $|F_1|^2$. Both require total absolute mass at most one.

[DivisorLabels.lean](Lean/DivisorLabels.lean) counts choices of multiplicities on the original prime support separately from submultisets of the prescribed factors. [LabelGrowth.lean](Lean/LabelGrowth.lean) gives $J_1=4J+80n$ for the pair of gcd labels. The proof allows this larger fixed exponent by choosing $B$ afterwards. The actual analytic step of producing a center satisfying (30) is still open.

### One finite ring for all selected denominators

Fix $\beta$ and form $\mathfrak I=\prod_{\mathfrak q}\mathfrak q$ over the selected denominators. Every free product must be a unit in $R=\mathcal O_F/\mathfrak I$. Let $U$ denote its weighted additive transform, $U_0$ the principal term, and $M_\chi$ the multiplicative moment. For any finite set $T$ of additive frequencies, [Units.simultaneous](Lean/CommonModulus.lean) proves

$$
\sum_{\theta\in T}|U(\theta)-U_0(\theta)|^2
\le \frac{|R|}{|R^\times|}
\left(\sum_{\chi\in A(T)} |M_\chi|\right)^2 .
$$

Here $A(T)$ consists of nonprincipal characters with a nonzero Gauss sum at some $\theta\in T$. [UnitParseval.lean](Lean/UnitParseval.lean) and [GaussTransfer.lean](Lean/GaussTransfer.lean) also prove the single-modulus identities. For the simultaneous estimate, additive Parseval gives total Gauss energy $|R|\,|R^\times|$ for each character. Three facts keep this useful for large $\mathfrak I$.

* [PrimitiveSelection.lean](Lean/PrimitiveSelection.lean) proves that every detected character descends to a primitive character whose conductor divides a selected denominator. Selection is injective on primitive data, so there is no sum over repeated lifts. [ConductorRange.lean](Lean/ConductorRange.lean) gives $X$-smooth conductors of norm at most $X^{4K+10}$ with at most $(J+40n+B/\log 2+2)\log L$ distinct primes.
* [UnitDensity.lean](Lean/UnitDensity.lean) and [PeriodBound.lean](Lean/PeriodBound.lean) give $|R|/|R^\times|\le e^{2J+1}L$ eventually. The ratio depends only on prime support. No estimate for the norm of the common period is needed.
* [CrossedCenters.lean](Lean/CrossedCenters.lean) proves the injection $(x,y)\mapsto(bx,cy)$ on pairs with $ax=ay$ for pairwise coprime coefficients. Thus the three square sums can be taken on the **images** of the three multiplication maps. [CenterError.lean](Lean/CenterError.lean) bounds the error of replacing all three factors by their principal terms by $7A^2E$ when the principal and error norms are bounded by $A$ and $E\le A$.

[FrequencyModule.lean](Lean/FrequencyModule.lean), [ExactFrequencies.lean](Lean/ExactFrequencies.lean) and [CenterBlocks.lean](Lean/CenterBlocks.lean) identify this calculation with the actual center sum and the project's [local Euler terms](../../localized-polylogarithms/Lean/LocalEuler.lean). With principal bound $M$ and total primitive error $M/L^{12}$, [AdmittedPeriods.lean](Lean/AdmittedPeriods.lean) and [CenterScale.lean](Lean/CenterScale.lean) give a pointwise replacement error at most $7e^{2(2J+1)}L^{-10}M^3$.

### The moving Euler product

[MovingEuler.lean](Lean/MovingEuler.lean) proves a half-moment bound for the absolute Euler coefficients. Each exceptional prime of norm $Q$ costs at most $2/\sqrt Q$ in the exponent. With at most $40n\log L$ new primes above $w_0=\exp\sqrt L$, the half-moment is eventually bounded by a constant $C$ depending only on the field and $J$. For **any** finite set containing every nonzero ideal of norm at most $T>0$, [EulerCutoff.lean](Lean/EulerCutoff.lean) and [EulerUniform.lean](Lean/EulerUniform.lean) bound the difference between the finite sum for the frozen triple and the original series by

$$
C/\sqrt T+2C/\sqrt{w_0}.
$$

The original series is bounded below by the positive value obtained with just the norm-two primes exceptional. This proves uniform stability and both bounds independently of the hard character estimates.

## From single positions to block moments

The block hypothesis has a separate proof in [SectionMoments.lean](Lean/SectionMoments.lean). For a finite set of primitive characters, express each moment by Fourier inversion as in (36). Reserve two groups of positions, leaving $m$ more positions. [ReservedGroups.lean](Lean/ReservedGroups.lean) assumes square integrals at most $L^A$ for each reserved group on each of a countable partition of windows. It bounds the sum of the absolute products of the two groups on each window.

On the central window the remaining factors have bound $C L^{-1/5}$ for nonprincipal characters. On the other windows use the bound one and a summable majorant for the Fourier kernel. If the normalized tail sum is at most $L^{-m/5}$, [ReservedDecay.lean](Lean/ReservedDecay.lean) proves the $L^{-12}$ saving whenever $m/5\ge A+12$. The constant $C^m+1$ is retained. [PrincipalWindow.lean](Lean/PrincipalWindow.lean) treats a central bound $g(\nu)+C L^{-1/5}$ for the principal character by integrating $(2g)^m$ separately. The error term uses the same two reserved groups.

[GramSchur.lean](Lean/GramSchur.lean) and [GramAtoms.lean](Lean/GramAtoms.lean) give the compact-window Schur argument used in Lemma 7.1. The arithmetic estimate on each row of the Gram kernel is still required. One must also construct the partition, prove the transform identities and kernel bounds (35)–(36), and obtain the one-position estimates (24)–(25) for the same laws.

## From counts to the grid

[CountTransfer.lean](Lean/CountTransfer.lean) keeps the original counting weights in the numerator of each matrix entry. Compare the original cylinder probability with its transported mass in the denominator. Suppose the uncorrected count divided by the original probability differs from $\mathfrak S\,k$ by at most $\mathfrak S\,e$, the probability ratio differs from one by at most $\varepsilon$, $|k|\le M$, and the continuum kernel differs from the sampled value by at most $\omega$. Then the normalized entry error is at most

$$
\omega+e+(M+e)\varepsilon.
$$

This avoids changing the free-position weights in the numerator. The theorem requires the mass ratio for every cylinder, positive transported cell masses, a realization of the discrete observations, and a continuum lower bound exceeding the matrix size times the entry error. The counting tests use only the union of two supports of size at most $n$ each.

## Remaining work in proof order

1. **Cancellation and laws, §§4–5.** [The prime-power guide](PrimePowers.md) covers the complete local sums for residual exponent at least two. Prove the finite-field estimate for exponent one, the differencing and good-shift bounds, and the passage back to boxes. Build a common family of weighted, separated factors with all the deletion, concentration, smoothness, atom and transform bounds of Proposition 5.1.
2. **Large frequencies, §6.** Construct the pointwise approximation (30) from the bilinear estimate (29), with constants uniform over the allowed factors. Verify the atom and size bounds for the same data. The local square bounds, grouping and outside integral then follow as above.
3. **Continuous analysis, §§7–8.** Prove the arithmetic Gram row estimate and instantiate the window argument. Establish the local oscillatory estimates at every place. Use the weak limit of the laws for the convergence at fixed offset, and Fourier inversion with the chosen Haar measure for the actual surface functional.
4. **Arithmetic realization, §§2–3 and 9.** Supply the continuum lower bound, cell transport, row tests and the admissible triples and samples with the required heights. Connect the resulting grid to [the localization criterion](Lean/LocalizationCriterion.lean) and [the rational restriction](../common-prime-cutoff/Lean/CommonPrimes.lean). See the [application guide](README.md) for the separate statements in §§10–12.

For work on §6, start at [Lifts.Approx](Lean/LargeApproximation.lean) and the project’s [slope argument](../../localized-polylogarithms/Lean/SlopeLocal.lean). The existing result uses a different tile scale and a particular law. Isolate its finite estimate with the product atom bound and the two block lengths as variables. A first target over the rationals would test both the large-value threshold and the allowed conductor scale for Common Prime Cutoff.
