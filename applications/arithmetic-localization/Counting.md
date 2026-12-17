# Uniform counting for the two cutoff papers

[Arithmetic Localization, Proposition 5.2](paper/Arithmetic-Localization.pdf#page=17) · [Common Prime Cutoff, Proposition 6.2](../common-prime-cutoff/paper/Common-Prime-Cutoff.pdf#page=16) · [Application index](../README.md)

**Status.** Lean proves the two formulas conditional on explicit inputs. The [assignment and outside-integral proof](Assignment.md) now starts from a weighted candidate set, constructs separated laws and proves the estimates needed outside the full arcs. Constructing the initial candidates, evaluating the contribution on the arcs and identifying the surface functional remain open.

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
| [Assignment.Experiment.outside](Lean/OutsideTheorem.lean) | Uniform outside-integral estimate and regularity at the original block lengths, for the three blocks constructed from a common assignment. |
| [Frequency.Factors.uniform](Lean/FactorCount.lean) | Product-test count from the position, moment and continuous-model inputs below. The constructor `Factors.estimates` supplies the [Frequency.Estimates](Lean/UniformCount.lean) required by `Condition.Input`. |
| [gridOfCounts](Lean/CountTransfer.lean) | A finite transfer from estimates on prescribed marginals to the matrix restriction under the continuum lower bound, a comparison of masses and the stated sampling hypotheses. |

[ConditionalDraw.lean](Lean/ConditionalDraw.lean) defines the count as a finite sum divided by the probability of the prescription **before** imposing the equation. [IndependentBlock.lean](Lean/IndependentBlock.lean) proves that this normalization leaves exactly the product law on the free positions. The third coefficient is stored with a minus sign. Both the original triple and the triple after multiplying by prescribed factors must satisfy [MainData.Coeff](../../localized-polylogarithms/Lean/MainData.lean), including pairwise coprimality and divisibility of the product by every prime of norm two.

## How to supply the inputs

Use a single type of indices $i$ including every admissible choice. The filter `comap X atTop` expresses uniformity across the fibers, even infinite ones. For each product test construct [Factors.Inputs](Lean/FactorCount.lean). Here $L=\log X$, $E$ is the loss exponent per position, $H$ is the trace height in §6 and $B$ denotes the paper's $B_*$. The [earlier constructor](Lean/CanonicalCount.lean) remains available for a direct proof from grouped estimates.

| Field | Required evidence | Checked tools |
| --- | --- | --- |
| `frozen` | Bounded original support and a list of at most $2n$ prescribed ideals with $\Omega\le20\log L$ and prime norms in $(\exp\sqrt L,X]$. Their product multiplies the original coefficient ideal to the frozen one. | [Experiment.support](Lean/ThreeBlocks.lean) constructs these data. [Frozen.allowed](Lean/FrozenEvidence.lean) gives the moving prime support estimates. |
| `factors` | The [three free blocks](Lean/FreeBlocks.lean), their box and one-position mass bounds, and the scale and arc definitions. | [Experiment.blocks](Lean/TrialFromPositions.lean) constructs these from [assigned position laws](Assignment.md) at the [paper's scales](Lean/PaperScales.lean). [Factors.section_six](Lean/FrozenEvidence.lean) derives regularity and grouping. |
| `budget` | With $\Delta=rE+1$ and $J_1=4J+80n$, take $B\ge 3\Delta+2J_1+4$. | [OutsideDecay.lean](Lean/OutsideDecay.lean) gives the bound $L^\Delta/\sqrt X+L^{-2}$. [Experiment.outside](Lean/OutsideTheorem.lean) also permits any larger $\Delta$ if $B$ is adjusted. |
| `moments` | Avoidance of the primes of the period and [BlockBounds](Lean/SectionMoments.lean) for each of the three shifted blocks at $H(\beta)\le L^B$. | [ConductorRange.lean](Lean/ConductorRange.lean) restricts the necessary primitive conductors. [WindowMoments.lean](Lean/WindowMoments.lean) supplies the moment estimates from the transform inputs described below. |
| `measurable`, `decay`, `convergence` | A measurable continuous-model term $g_i(\beta)$ bounded by $M(\beta)^3$, with the product of the three discrete principal transforms approaching $g_i(\beta)$ at each fixed $\beta$. The limit is uniform in the moving data. | [TraceIntegral.lean](Lean/TraceIntegral.lean) proves integrability of $M^3$ for $M=C H^{-1/2}$ in the project's trace-dual coordinates, using [HeightIntegral.lean](Lean/HeightIntegral.lean) at real and complex places. [ArcLimits.lean](Lean/ArcLimits.lean) applies dominated convergence to the difference. |

For the final passage to continuous tests, identify $\int g_i=I_i(f)$ by Fourier inversion, supply positivity and a uniform bound on $I_i(1)$, and exhibit a multiplicatively closed family of block tests containing $1$ whose real algebra separates points. [DenseCounts.lean](Lean/DenseCounts.lean) obtains the discrete mass bound from the constant test and applies Stone–Weierstrass. The identification with the draft's surface measure is still required.

## Four proof choices

### Full arcs at the original block length

[SignedCount.lean](Lean/SignedCount.lean) uses exact Fourier inversion on the project's torus. At offset $\beta$, the denominator $\mathfrak q$ is selected if some nonzero auxiliary ideal $\mathfrak D$ satisfies

$$
\mathfrak q\mid\mathfrak D(A_1 A_2 A_3),\qquad
N\mathfrak D\,H(\beta)\le L^B.
$$

Each denominator occurs once even when there are many witnesses. Taking $\mathfrak D=\mathfrak q$ gives the entire range $N\mathfrak q\le L^B/H(\beta)$ needed later. [ArcShapes.lean](Lean/ArcShapes.lean) integrates compact sets that may vary with the denominator.

[RationalTorus.lean](Lean/RationalTorus.lean) represents every center of nonzero conductor by a field element in trace-dual coordinates. The same uniqueness argument used for the local square bounds, with multiplier one, proves disjointness in [TraceRegular.lean](Lean/TraceRegular.lean) when $Y^d\ge X^{7K+5}$. At $Y=X^{D/d}T^r$ this follows from $r\ge100K$ in the paper's range. The [integer-annihilator proof](Lean/CanonicalSeparation.lean) remains available for longer blocks.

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

[DivisorLabels.lean](Lean/DivisorLabels.lean) counts choices of multiplicities on the original prime support separately from submultisets of the prescribed factors. [LabelGrowth.lean](Lean/LabelGrowth.lean) gives $J_1=4J+80n$ for the pair of gcd labels. The proof allows this larger fixed exponent by choosing $B$ afterwards. [FreeInverse.lean](Lean/FreeInverse.lean) supplies the center satisfying (30) from the free-position laws.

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

1. **Cancellation and laws, §§4–5.** [The prime-power guide](PrimePowers.md) covers the complete local sums for residual exponent at least two. Prove the finite-field case, differencing, good shifts and passage to boxes. Construct the unassigned [candidates](Lean/CandidatePrimes.lean) by sieving and deleting forbidden primes, large primes and large $\Omega$. Prove the uncolored estimates and mass error. Specialize [the Lipschitz transfer](Lean/LipschitzTransfer.lean) to the smooth logarithmic tests in (24)–(25).
2. **Use the same laws throughout.** In [Factors.Inputs](Lean/FactorCount.lean), use the laws from [Assignment.prepare](Lean/PrepareLaws.lean) for the `factors` field and supply the `moments` field for those very laws. The outside estimate in §6 is already proved on this family.
3. **Continuous analysis, §§7–8.** Prove the arithmetic Gram row estimate and instantiate the window argument. Establish the local oscillatory estimates at every place. Use the weak limit of the laws for the convergence at fixed offset, and Fourier inversion with the chosen Haar measure for the actual surface functional.
4. **Arithmetic realization, §§2–3 and 9.** Supply the continuum lower bound, cell transport, row tests and the admissible triples and samples with the required heights. Connect the resulting grid to [the localization criterion](Lean/LocalizationCriterion.lean) and [the rational restriction](../common-prime-cutoff/Lean/CommonPrimes.lean). See the [application guide](README.md) for the separate statements in §§10–12.

The next arithmetic input can be stated before any random assignment. Supply one uncolored weighted set satisfying [Candidates](Lean/CandidatePrimes.lean) with total mass $1+O(L^{-3/10})$, the box lower bound and the estimates (24)–(25) for its weights. [The assignment proof](Assignment.md) explains the uniform passage to the separate laws.
