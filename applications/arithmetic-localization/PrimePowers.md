# Complete sums at prime powers

[Arithmetic localization §4](paper/Arithmetic-Localization.pdf#page=11) · [Counting guide](Counting.md) · [Lean statements](Lean/CompleteLocal.lean)

The two theorems in [CompleteLocal.lean](Lean/CompleteLocal.lean) prove the local estimate for residual exponent $r\ge 2$. They start with the residual phase in (21) or (22). They do **not** assume cancellation, a bound on the number of critical residues or a formula for translating the phase.

## Statement

Fix a prime ideal $\mathfrak p$ in the integers of a number field, with $q=N\mathfrak p$. Write $r=d+m$ with $1\le m\le d$. The paper takes $m=\lfloor r/2\rfloor$. The letter $d$ on this page denotes the shift exponent. For a finite nonempty index set $J$ and integral shifts $s_j$, put $V(x)=0$ when any $x+s_j$ is a nonunit modulo $\mathfrak p^r$. Otherwise use one of the following two functions.

| Theorem | Function on the unit locus | Coefficient $w_j$ for the derivative |
| --- | --- | --- |
| `complete_multiplicative` | $\chi(\prod_j(x+s_j)^{\epsilon_j})$ for a primitive multiplicative character and $\epsilon_j\in\{1,-1\}$ | $\epsilon_j$, with $t=0$ in the degree bound |
| `complete_additive` | $\psi(\sum_j c_j(x+s_j)^{-t})$ for a primitive additive character | $-t c_j$ |

Lean writes these as products of the values of the character. It uses the project's [ideal definition of a primitive multiplicative character](../../localized-polylogarithms/Lean/PrimitiveBlock.lean) and Mathlib's `AddChar.IsPrimitive`. The coefficients and shifts are reduced from the ring of integers.

Suppose $s_i=0$ for one $i$, $v_{\mathfrak p}(w_i)\le a$ and $v_{\mathfrak p}(s_j)\le b$ for $j\ne i$. In the multiplicative case $a=0$ automatically. Put $h=|J|-1$. If

$$
a+h(t+1)b < \lceil m/2\rceil,\qquad D\ge\max(1,h(t+1)),
$$

then the verified bound is

$$
\frac{1}{q^r}\left|\sum_{x\bmod\mathfrak p^r} V(x)\right|
 \le \frac{D}{q^{\lceil m/(2D)\rceil}}.
$$

All the valuation conditions in Lean use membership or nonmembership in ideal powers. There is no unramifiedness requirement. Only separation from the distinguished shift is needed for this estimate.

## Proof over the original ring of integers

1. [SquareZeroStep.lean](Lean/SquareZeroStep.lean) selects $e\in\mathfrak p^d\setminus\mathfrak p^{d+1}$. Multiplication by $e$ embeds the additive group modulo $\mathfrak p^m$ into the quotient modulo $\mathfrak p^r$. Products of any two images vanish. For the two character types, $h\mapsto\chi(1+eh)$ and $h\mapsto\psi(eh)$ are primitive on the smaller quotient.
2. [PoleShifts.lean](Lean/PoleShifts.lean) and [PoleMean.lean](Lean/PoleMean.lean) give the exact translation by $eh$. The unit locus is unchanged. On it the multiplier is a smaller additive character evaluated at $h$ times the sum of $w_j(x+s_j)^{-t-1}$. [PrimePowerMean.lean](Lean/PrimePowerMean.lean) averages over $h$. Orthogonality and [clearing denominators](Lean/StationarySum.lean) leave only roots modulo $\mathfrak p^m$ of

$$
P(X)=\sum_{j\in J}w_j\prod_{\ell\ne j}(X+s_\ell)^{t+1}.
$$

3. [CriticalPolynomial.lean](Lean/CriticalPolynomial.lean) proves $\deg P\le h(t+1)$ and evaluates $P(0)$. Just one term remains. The stated budget gives $P(0)\notin\mathfrak p^{\lceil m/2\rceil}$.
4. [RootSeparation.lean](Lean/RootSeparation.lean) replaces the paper’s Lagrange interpolation step. For $k=\lfloor(m-1)/(2D)\rfloor$, suppose there are $D+1$ roots distinct modulo $\mathfrak p^{k+1}$. Choose one root $y$ and write $P(X)-P(y)=(X-y)Q(X)$. At every other root the division loses at most $k$ powers of $\mathfrak p$. Induction on $D$ forces every value of $P$ into $\mathfrak p^{m-Dk}$, contradicting step 3. This argument works over any Dedekind domain.
5. [CriticalResidues.lean](Lean/CriticalResidues.lean) counts the fibers of reduction using [UnitRatio.fiber](../../localized-polylogarithms/Lean/UnitRatio.lean). At most $D$ classes survive modulo $\mathfrak p^{k+1}$ and $k+1=\lceil m/(2D)\rceil$.

## A small check on signs

Take $q=3$, $r=6$, $m=3$ and shifts $0,1$. The multiplicative phase $\chi(x(x+1))$ and the additive phase $\psi(1/x-1/(x+1))$ both have one stationary orbit. Clearing the denominator gives $2x+1$ or its negative, hence $x=13\bmod 27$. The [independent check](checks/check_prime_powers.py) verifies every translation in this example and eight others at 2, 3 and 5 directly with integer exponents of roots of unity. It includes odd residual exponents and a derivative coefficient divisible by 3.

## Where this enters the paper

For the subset shifts of §4, the distinguished index is the empty subset. In (22), lift the coefficients of the additive phase to the ring of integers and use their derivative coefficients in the budget. One still has to construct these shifts from the conductor, prove the good-tuple and valuation estimates including the factorial in (22), derive (21) and (22) by differencing, and return to the original incomplete box. Residual exponent one requires a separate finite-field estimate. This local result alone does not give Lemma 4.1.
