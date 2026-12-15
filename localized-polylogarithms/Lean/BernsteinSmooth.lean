import Mathlib.Analysis.SpecialFunctions.Bernstein
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Bounds on derivatives of the Bernstein basis

The index is an arbitrary natural number. The estimates include the
constant polynomial at degree zero and the case of derivative order zero.
-/

namespace BernsteinSmooth
open Polynomial Finset
open scoped unitInterval

/-- The zeroth-order estimate follows from nonnegativity and the
partition of unity. -/
theorem basis_bound (n k : ℕ) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    |(bernsteinPolynomial ℝ n k).eval x| ≤ 1 := by
  by_cases hk : n < k
  · rw [bernsteinPolynomial.eq_zero_of_lt ℝ hk, eval_zero, abs_zero]
    exact zero_le_one
  let z : I := ⟨x,hx⟩
  let i : Fin (n+1) := ⟨k,Nat.lt_succ_of_le (le_of_not_gt hk)⟩
  change |bernstein n i z| ≤ 1
  rw [abs_of_nonneg bernstein_nonneg]
  exact (single_le_sum (f := fun j : Fin (n+1) => bernstein n j z)
    (fun _ _ => bernstein_nonneg) (mem_univ i)).trans_eq (bernstein.probability n z)

/-- Iterate the two-term derivative formula, without a loss depending
on the position of the basis element or its distance from an endpoint. -/
theorem derivative_bound (n k r : ℕ) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    |(derivative^[r] (bernsteinPolynomial ℝ n k)).eval x| ≤ (2 * (n : ℝ)) ^ r := by
  induction r generalizing n k with
  | zero =>
    rw [Function.iterate_zero_apply, pow_zero]
    exact basis_bound n k hx
  | succ r ih =>
    have hstep (j : ℕ) :
        |(derivative^[r] (bernsteinPolynomial ℝ (n - 1) j)).eval x| ≤ (2 * (n : ℝ)) ^ r := by
      refine (ih (n-1) j).trans ?_
      exact pow_le_pow_left₀ (by positivity)
        (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Nat.sub_le n 1)) (by positivity)) r
    rw [Function.iterate_succ_apply, pow_succ]
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg _
    have he : (2 * (n : ℝ)) ^ r * (2 * n) = (n : ℝ) * ((2 * n) ^ r + (2 * n) ^ r) := by ring
    rw [he]
    cases k with
    | zero =>
      rw [bernsteinPolynomial.derivative_zero, neg_mul, iterate_derivative_neg,
        iterate_derivative_natCast_mul, eval_neg, abs_neg, eval_mul, eval_natCast,
        abs_mul, abs_of_nonneg hn]
      exact mul_le_mul_of_nonneg_left
        ((hstep 0).trans (le_add_of_nonneg_right (by positivity))) hn
    | succ k =>
      rw [bernsteinPolynomial.derivative_succ, iterate_derivative_natCast_mul,
        iterate_derivative_sub, eval_mul, eval_natCast, eval_sub, abs_mul, abs_of_nonneg hn]
      exact mul_le_mul_of_nonneg_left
        ((abs_sub _ _).trans (add_le_add (hstep k) (hstep (k+1)))) hn

theorem iteratedDeriv_eval (p : ℝ[X]) (r : ℕ) :
    iteratedDeriv r (fun z : ℝ => p.eval z) = fun z => (derivative^[r] p).eval z := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [iteratedDeriv_succ, ih, Function.iterate_succ_apply']
    funext z
    exact Polynomial.deriv _

/-- The analytic derivatives of the ambient polynomials, evaluated at
any point of the closed interval, including both endpoints. -/
theorem iteratedDeriv_bound (n k r : ℕ) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    |iteratedDeriv r (fun z : ℝ => (bernsteinPolynomial ℝ n k).eval z) x| ≤
      (2 * (n : ℝ)) ^ r := by
  rw [iteratedDeriv_eval]
  exact derivative_bound n k r hx

end BernsteinSmooth

#print axioms BernsteinSmooth.basis_bound
#print axioms BernsteinSmooth.derivative_bound
#print axioms BernsteinSmooth.iteratedDeriv_eval
#print axioms BernsteinSmooth.iteratedDeriv_bound

