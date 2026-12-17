# From prime assignment to the outside integral

[Arithmetic localization, §§5–6](paper/Arithmetic-Localization.pdf#page=14) · [Full counting argument](Counting.md) · [Final Lean theorem](Lean/OutsideTheorem.lean)

**What is proved.** For each sufficiently large $X$, start with a weighted candidate set satisfying the conditions below. One assignment of prime ideals to positions works for all the indicated box and character tests. After normalization it gives the product atom bounds of Proposition 5.1. For these laws Lean proves (30), the local bounds (31), disjointness of the full arcs and the uniform estimate for the integral outside them. These results apply over any number field, including $\mathbb Q$.

**What is still needed.** Producing the initial candidates from the sieve and proving the transform estimates (24)–(25) for the resulting laws are separate problems. The estimate here does not evaluate the integral on the full arcs. That part needs the remaining work in [§§7–8](Counting.md#remaining-work-in-proof-order).

## 1. Start with the unassigned candidates

Write $L=\log X$, $d=[F:\mathbb Q]$, $w_0=\exp(\sqrt L)$ and $T^d=X\exp(L^{7/10})$. The input to [Assignment.prepare](Lean/PrepareLaws.lean) is a finite subset $S$ of the ring of integers, nonnegative weights $w$ on $S$ and fixed box constants $a>0$ and $b\ge 0$. The following conditions appear in [Candidates](Lean/CandidatePrimes.lean) and the statement of `prepare`.

* Each $x$ is nonzero. Its prime ideal divisors have norms in $(w_0,X]$, and $\Omega((x))\le20\log L$.
* At every embedding, $aT\le|\sigma(x)|\le bT$. Each weight is at most $L/T^d$, and $|\sum w-1|\le 1/4$. The separate upper bound $\sum w\le2$ follows immediately.
* The size bound $T^d\le X^2$ holds eventually by [Factors.slow](Lean/PaperScales.lean). The coordinate map for the box tests is arbitrary. It can be chosen as the integral basis coordinates of $x/T$.

For the experiment in §6 take $b\ge1$, $a=1/b$ and a position set $C=\mathrm{Fin}(3)\times\mathrm{Fin}(r)$, with $r>0$. Require each candidate to be coprime to the product of the original coefficients. This is where avoidance of the forbidden primes enters the construction.

## 2. Choose a single coloring

For position $i$, multiply $w(x)$ by $|C|^{\omega((x))}$ if all the prime divisors of $(x)$ receive color $i$, and by zero otherwise. Call the resulting weights $w_i$. By [ColorVariance.first_moment](../../localized-polylogarithms/Lean/ColorVariance.lean), the correction preserves expectation. Any two candidates with positive corrected weights in distinct positions are coprime.

For every fixed natural number $m$, [Assignment.all_tests](Lean/BoxAssignment.lean) proves that one coloring gives

$$
\left|\sum_{x\in S\cap Q}(w_i(x)-w(x))\chi(x)\right|
   <\varepsilon,\qquad \varepsilon=\exp(-\sqrt L/8),
$$

simultaneously for all $i$, all coordinate boxes $Q$, the constant test, and **all** multiplicative characters of every nonzero modulus of norm at most $X^m$. In particular take $m=4K+10$. [FiniteBoxes.lean](Lean/FiniteBoxes.lean) encodes a nonempty box intersection by two witnesses per coordinate. [AllCharacters.lean](Lean/AllCharacters.lean) uses the unit group cardinality and the project's [ideal count](../../localized-polylogarithms/Lean/TileIndex.lean). [TestBudget.lean](Lean/TestBudget.lean) combines these estimates into a polynomial bound for the number of tests.

Here is the exponential estimate used in place of the draft's sharp Hoeffding constant. Write $M=L^{20\log |C|}$ and let $I_p$ be the uncorrected mass of multiples of $p$. Changing just $p$ costs at most $b_p=M I_p$ for either real component of a bounded test. [IncidenceEnergy.lean](Lean/IncidenceEnergy.lean) gives

$$
\sum_p b_p^2\le M^2\,\max_p I_p\, (20\log L)\sum_x w(x).
$$

The [lattice bound on multiples](../../localized-polylogarithms/Lean/PrimeIncidence.lean) gives $I_p\le (4b)^d L/w_0$. Thus the sum of squares is eventually at most $V=\exp(-3\sqrt L/4)$. This step uses no asymptotic count of prime ideals. [Assignment.centered_moment](Lean/AssignmentMoment.lean) averages one prime at a time and bounds the centered real exponential moment by $\exp(t^2V/2)$. The [complex selection lemma](Lean/SimultaneousColor.lean) works when $4N<\exp(\varepsilon^2/(8V))$. [ColorScale.lean](Lean/ColorScale.lean) checks this for every $N\le X^A$ with fixed $A$.

## 3. Normalize, condition and bound the atoms

Use the positive support of $w_i$, with law $\nu_i=w_i/\sum w_i$. The total before normalization is at least $1/2$ for large $X$. [Prepared.box_error](Lean/PrepareLaws.lean) bounds the normalized discrepancy on each test above by $|\sum w-1|+2\varepsilon$. The unnormalized estimate also controls test functions that vary with the cutoff.

Suppose the coordinates $g$ lie in the half-open unit cube. This can be arranged by rescaling a fixed enclosing box before choosing the coloring. For fixed natural numbers $E,A$, let $|f|\le1$ and $|f(x)-f(y)|\le L^E\|g(x)-g(y)\|_\infty$. [Assignment.lipschitz](Lean/LipschitzTransfer.lean) proves, for all sufficiently large $X$,

$$
\left|\sum_x \nu_i(x) f(x)\chi(x)-\sum_x w(x) f(x)\chi(x)\right|
\le \left|\sum_x w(x)-1\right|+\frac{5}{L^A}.
$$

[SpatialMesh.lean](Lean/SpatialMesh.lean) partitions each coordinate into $N=\lceil L^{E+A}\rceil$ equal bins and chooses one representative per occupied cell. [NormalizeOnce.lean](Lean/NormalizeOnce.lean) sums the unnormalized discrepancies before paying for the total mass error once. [MeshScale.lean](Lean/MeshScale.lean) bounds the cell count times the discrepancy. To apply this to (24)–(25), verify the coordinate and Lipschitz hypotheses for the specific logarithmic characters, and prove the uncolored estimates and mass error for the sieve weights.

[Prepared.laws](Lean/AssignedDraw.lean) bounds the absolute mass at each principal ideal by $L^{C_r}/T^d$ for $C_r=3+20\log(3r)$. The [generator bound](Lean/GeneratorAtoms.lean) uses the two sides of the fixed box. [SeparatedAtoms.lean](Lean/SeparatedAtoms.lean) shows that equality of products forces equality of every factor ideal by coprimality across positions. A product of $t$ distinct positions therefore has maximum atom at most $L^{t C_r}/T^{dt}$, including under complex test weights of modulus at most one.

[PositionSystem.lean](Lean/PositionSystem.lean) allows different alphabets in different positions. [ConditionedProduct.lean](Lean/ConditionedProduct.lean) reindexes the prescribed event by its free coordinates and proves exact cancellation of the prescribed probabilities. [ThreeBlocks.lean](Lean/ThreeBlocks.lean) constructs the frozen coefficient triple, including the prime condition at norm two. [Experiment.identify](Lean/OutsideTheorem.lean) checks that a test factoring into the three free masks gives precisely the count used by the frequency proof.

## 4. Derive (30) by a finite lattice estimate

Let $\ell=2K+3$, $V=T^\ell$ and $W=T^{r-s_1-\ell}$ in this section. Here $V$ denotes the short-block scale. The inequalities $W\ge V^2$ and $V^d\ge X^2(X^K)^2$ give room for a different proof of (30).

1. [Inverse.bilinear](Lean/BilinearDraw.lean) uses [ProductBilinear.finite](../../localized-polylogarithms/Lean/ProductBilinear.lean) with $d+1$ convolutions of an integral-basis walk. For a short-block difference $h$, let $\delta_h$ be the largest chord distance from 1 in the basis phases at $A_1\alpha h$. The kernel is $(3/(1+U\delta_h))^{d+1}$ with $U=\lceil W\rceil$. Parseval bounds both block energies even with repeated products.
2. [DifferenceBudget.lean](Lean/DifferenceBudget.lean) discards zero and the differences with $U\delta_h>V$. The box contains $O(V^d)$ differences, so their discarded kernel sum is bounded. The retained trace-dual errors are $O(1/V)$ and the corresponding determinants stay in a fixed box. At $|F_1|^2>1/(X(X^K)^2)$ the [common-slope argument](Lean/ShortSlope.lean) gives a field center.
3. [ScalePacking.lean](Lean/ScalePacking.lean) retains the individual errors in a dyadic packing bound and recovers the full anisotropic height. [Inverse.pointwise](Lean/InverseDraw.lean) proves all three estimates in (30). This proves the needed consequence of the Gaussian estimate (29) by a finite argument.

## 5. The final uniform bound

Take $K\ge D+2n+3$, $r\ge100K$, $Y=X^{D/d}T^r$, $D\ge0$ and a bound $J$ on the number of original prime divisors. The normalized coefficient sizes at all places must be between $1/b$ and $b$, and the original triple must have prime support below the cutoff. Put $J_1=4J+80n$. For $\Delta\ge rC_r+1$ and $B\ge3\Delta+2J_1+4$, [Experiment.outside](Lean/OutsideTheorem.lean) proves regularity and

$$
\left|Y^d\int_{\mathbb T\setminus\mathfrak M} F_1 F_2 F_3\,d\alpha\right|
\le L^\Delta/\sqrt X+L^{-2}.
$$

The result is uniform over prescriptions of at most $2n$ positions, the candidate sets and assignments satisfying the stated bounds, admissible triples and arbitrary real product tests bounded by one at each position. [PaperScales.lean](Lean/PaperScales.lean) checks the powers of $X$ with the original block length. The larger fixed group exponent $J_1$ can be accommodated by choosing $B$ after the other parameters. See [the counting guide](Counting.md) for the two gcd labels, the local square estimates and the remaining inputs on the full arcs.
