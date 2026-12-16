# One sum for a finite range of weights

[Arithmetic localization](README.md) · [Theorem 10.3 in the draft](paper/Arithmetic-Localization.pdf) · [Lean statement](Lean/WindowCutoff.lean)

## Statement and scope

Fix a number field $F$, a positive real $\eta$ and a largest weight $N\ge 2$. Require every argument $x$ to satisfy

$$
\left|\sigma(x)-\tfrac12\right|<\min(\eta,\tfrac14)
$$

at every infinite place. This is [`PeriodCriterion.region`](../../localized-polylogarithms/Lean/PeriodCriterion.lean). Conjugation preserves the inequality.

Use the same families of rational target spaces, regulators and symbol maps as the main theorem. In Lean, weight $m$ is indexed by $j=m-2$, and `K m` models $K_{2m-1}(F)_{\mathbb Q}$. Assume the following two inputs in the main project's normalization.

* [`Borel`](../../localized-polylogarithms/Lean/ZagierPublishedLattice.lean) gives the finite rank, a full regulator lattice in the image and its covolume formula.
* [`Diagram`](../../localized-polylogarithms/Lean/ZagierPublished.lean) gives the regulator of each integral cycle class as $(m-1)!$ times its vector of periods.

[`simultaneous_cutoff`](Lean/WindowCutoff.lean) proves that **there is a finite set $B$ of arguments, fixed before the target tuple**, with the following properties for all sufficiently large real $X$.

1. Every $x\in B$ lies in the window. Both $x$ and $1-x$ are units outside primes of norm at most $X$, and $H_{\mathrm{abs}}(x)\le X$.
2. Given any tuple $(t_2,\ldots,t_N)$ of target classes, there are one positive $q\in\mathbb Q$ and one finite integral sum $z$ supported in $B$. Each boundary of $z$ vanishes integrally and $q\Psi_m(z)=t_m$ in every displayed weight.

The bound on $X$ is ineffective. The denominator can depend on the tuple. The same statement applies by inclusion to any open set containing this window. Arbitrary open sets in Theorem 10.3 remain outside this argument.

## Why a common representative exists

The individual surjections do not by themselves give simultaneous surjectivity. A diagonal subspace of two equal vector spaces already illustrates the problem. The additional information comes from the logarithmic degree of the boundary terms.

1. **Combine the integral boundaries.** On the free group of sums in the window, take the map whose components are all the integral differentials. Its kernel is [`Common`](Lean/WindowCycles.lean). A linear combination of period coordinates vanishing on the common kernel factors additively through this combined boundary, using divisibility of the real target.
2. **Expand every boundary functional.** Weight two starts with the wedge of $\ell(1-x)$ and $\ell(x)$ in the real scalar extension of the multiplicative group. At higher weights, curry the functional in the last tensor factor. The [splitting lemma](Lean/LocalSplit.lean) separates the lower boundary from a real-linear functional on the lower period vector. Rationality on lower cycles comes from the individual regulator comparisons. Restoring the last tensor factor appends $\ell(x)$ to each term. Thus [`boundary_rows`](Lean/JointRows.lean) gives terms of **strictly positive logarithmic degree**, affine in $\ell(1-x)$, with a constant or a single period coordinate as multiplier.
3. **Separate the constants.** Move the original period combination to the other side. Its coefficients occupy degree zero, including where the same period also occurs with positive log degree. [`separate`](Lean/JointSeparation.lean) uses the main project's [number-field block theorem](../../localized-polylogarithms/Lean/GoncharovNumberField.lean) and [common positive laws](../../localized-polylogarithms/Lean/GoncharovCommon.lean). Every degree-zero entry vanishes. [`joint_separation`](Lean/JointBoundary.lean) then kills every linear functional in the tuple.
4. **Descend and clear denominators.** A proper image over $\mathbb Q$ would have a nonzero rational annihilator. Transport its components to real period coordinates using the real regulator isomorphisms and the factorials in the diagram. Step 3 forces the annihilator to vanish. [`onto` and `common_multiple`](Lean/WindowCycles.lean) give surjectivity and one positive integer clearing all components. [`integral_tuple`](Lean/WindowPublished.lean) passes back to the main project's literal quotient maps.
5. **Fix the support.** Lift a basis of the finite product of target spaces, take the union of its supports and clear denominators inside the subgroup supported there. [`fixed_support`](Lean/WindowSupport.lean) makes this choice once. Each nonzero field element has only finitely many nontrivial finite-place absolute values. Applying this to $x$ and $1-x$, then taking the height bounds over the finite union, proves the cutoff assertion.

## Reading the resulting sum

[`shared_period` and `prescribe`](Lean/WindowPeriods.lean) handle every embedding and track the factorial. [`allowable_all`](Lean/WindowAllowable.lean) proves the forward implication to the recursive contraction tests. At each step an integral homomorphism $F^\times\to\mathbb Z$ multiplies the coefficient of $[x]$ by its value at $x$. The contracted sum belongs to the lower common kernel after rationalization. The base test is the weight-two wedge. Identifying its zero-period subspace with the rational five-term relations requires a separate comparison.

The finite-support argument works because the target is fixed as $X$ grows. In the polynomial theorem and the common-prime generation problem, new prime coordinates enter the target at each cutoff. Those results still require estimates uniform in the moving set of primes.
