# Where to resume

## The first algebraic comparison

Start from [BarHomology](Tau/BarHomology.lean), [BarQuotient](Tau/BarQuotient.lean) and [Stabilization](OpenAI/Stabilization.lean). Work over a totally imaginary number field to use the sharp OpenAI upper bound. We have constructed the map

$$
b\colon H_3(\mathrm{GL}_2(F),\mathbb Q)\longrightarrow \mathbb Q\otimes_{\mathbb Z}P(F).
$$

For the trivial rational action the inhomogeneous simplex $(g,h,k)$ maps to six times the symbol of the cross-ratio of $v,gv,ghv,ghkv$. The formula is independent of $v$ on homology. The factor six kills the inversion and reflection defects on the integral presentation. It is unrelated to the factor four in localization.

The following steps remain open.

1. **Produce preimages.** For each integral weight-two cycle $z$, find a homology class $c$ with $b(c)=1\otimes [z]$. The compatibility theorem [space_eq](Tau/SymbolPeriods.lean) identifies the span to be hit. Producing tetrahedra with prescribed cross-ratios on chains alone does not give a cycle. Track the boundary in degree two as part of the construction.
2. **Construct stabilization.** Compare mathlib's inhomogeneous bar complex with the upstream stable construction in [StableStatement](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/OAI/NumberTheory/Transcendence/MixedTate/KTheory/StableStatement.lean). The desired linear map $s$ has source the same $H_3$ and target `ZagierRank.WeightSpace F 0`. In particular an identification between raw stable homology and the exact-category rational group cannot simply be assumed.
3. **Control the lost classes.** Prove $\ker s\subseteq\ker b$. Fixed-line classes are already killed by $b$. The converse inclusion is unnecessary. A different route is to prove the two homological bounds in `Bar.rank_of_homology` directly, but they concern a specific quotient and do not follow from the stable upper bound alone.

[rank_of_kernel](OpenAI/Stabilization.lean) proves the linear algebra at the end. It uses the image of $s$ as a subspace of the OpenAI model. Its input $H$ is abstract so it can be checked in Lean 4.34.1. The concrete bar map was checked in Lean 4.37.0. A single end-to-end term will require unifying those environments or a checked port.

## What that would buy

The proposed comparison gives `ZagierSymbols.RankBound F`. The checked theorem `Bloch.below_one` then converts such a bound for every totally imaginary field into `Below 1`. By the project reductions this would give rationality of weight-two cycle periods in every signature and a nonzero localized weight-three determinant over every number field. Nonzero alone does not identify its rational proportionality class with the zeta value.

## The independent arithmetic target

For the full weight-two result it is also possible to work directly on [Bloch.LeadingValue](Tau/BlochVolume.lean). Supply one tuple of integral exterior Bloch classes with a determinant $V$ satisfying

$$
 c_F(2)\,\pi^{r_2}=qV,\qquad q\in\mathbb Q^\times.
$$

The checked `leading_iff_local` then gives the desired localized determinant for every radius. This route does not need the stable rank argument. A nonzero determinant, a rank theorem or the functional equation alone leaves the rational scalar comparison unsettled.

For the positive-rank test case, `Results.eisenstein_local` already proves the conclusion. It is a useful check on signs, conjugate embeddings, powers of the discriminant and the distinction between exterior and antisymmetric squares.

## Building the next file

Place new Lean files under the directory for the intended toolchain. The verifier orders local imports and checks each file from a fresh output directory. Put a `#print axioms` for each new public endpoint at the end of the file. Re-run the preparation step for new external imports. See [REPLAY.md](REPLAY.md).
