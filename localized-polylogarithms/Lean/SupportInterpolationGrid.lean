import Mathlib

/-!
# Polynomial continuation on a finite arithmetic grid

On a grid of step h, the vanishing of the (M+1)st forward difference
determines every later ordinate from the preceding M+1. A polynomial
interpolating the initial segment therefore agrees on the whole grid.
This argument applies to any positive step, with no smoothness assumption.
-/
noncomputable section
open Finset Polynomial Function
open scoped Classical fwdDiff
namespace SupportInterpolation
set_option maxHeartbeats 1400000

variable {M : ℕ} {a b h : ℝ} {f : ℝ → ℝ}

theorem polynomial_step {P : ℝ[X]} (hp : P.natDegree ≤ M) (x h : ℝ) :
    (fwdDiff h)^[M+1] (fun y => P.eval y) x = 0 := by
  let Q := P.comp (C x + C h * X)
  have hq : Q.natDegree < M+1 := by
    have ha : (C x + C h * X).natDegree ≤ 1 := (natDegree_add_le _ _).trans
      (max_le (by simp) ((natDegree_C_mul_le _ _).trans (by simp)))
    rw [show Q = _ from rfl,natDegree_comp]
    exact Nat.lt_succ_of_le ((Nat.mul_le_mul hp ha).trans_eq (Nat.mul_one _))
  have he := congrFun (Polynomial.fwdDiff_iter_eq_zero_of_degree_lt hq) 0
  rw [fwdDiff_iter_eq_sum_shift] at he ⊢
  simpa only [Q,Pi.zero_apply,nsmul_eq_mul,zero_add,mul_one,eval_comp,eval_add,eval_C,
    eval_mul,eval_X,mul_comm h] using he

theorem determine_next {g : ℝ → ℝ} {n : ℕ}
    (hf : (fwdDiff h)^[n] f a = 0) (hg : (fwdDiff h)^[n] g a = 0)
    (he : ∀ k < n, f (a + k*h) = g (a + k*h)) :
    f (a + n*h) = g (a + n*h) := by
  have ht := hf.trans hg.symm
  simp only [fwdDiff_iter_eq_sum_shift, sum_range_succ, nsmul_eq_mul, Nat.sub_self,
    pow_zero,Nat.choose_self,Nat.cast_one,mul_one,one_smul] at ht
  rw [sum_congr rfl (fun k hk => congrArg
    (fun y : ℝ => ((-1 : ℤ)^(n-k) * n.choose k) • y) (he k (mem_range.mp hk)))] at ht
  exact add_left_cancel ht

def mesh (M : ℕ) (a h : ℝ) (i : Fin (M+1)) := a + (i.val : ℝ)*h

theorem mesh_injective (M : ℕ) (a : ℝ) (hh : 0 < h) : Injective (mesh M a h) := by
  intro i j he
  apply Fin.ext
  exact_mod_cast (mul_right_cancel₀ hh.ne' (add_left_cancel he))

theorem grid_agreement (hh : 0 < h) {P : ℝ[X]} (hp : P.natDegree ≤ M)
    (he : ∀ i, f (mesh M a h i) = P.eval (mesh M a h i))
    (hd : ∀ x ∈ Set.Icc a b, (fwdDiff h)^[M+1] f x = 0) (k : ℕ)
    (hk : a + k*h ≤ b) : f (a + k*h) = P.eval (a + k*h) := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases hsmall : k < M+1
    · exact he ⟨k,hsmall⟩
    have mono (l : ℕ) (hl : l ≤ k) : a + l*h ≤ b :=
      le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right
        (by exact_mod_cast hl) hh.le)) hk
    let j := k - (M+1)
    have hj : j + (M+1) = k := by unfold j; omega
    have hmem : a + j*h ∈ Set.Icc a b :=
      ⟨le_add_of_nonneg_right (by positivity),mono j (by omega)⟩
    have hshift (l : ℕ) : a + j*h + l*h = a + ((j+l : ℕ) : ℝ)*h := by
      rw [Nat.cast_add]; ring
    have hlast := determine_next (hd _ hmem) (polynomial_step hp _ _)
      (fun l hl => by
        rw [hshift]
        exact ih (j+l) (by omega) (mono _ (by omega)))
    rwa [hshift,hj] at hlast

theorem grid_polynomial (hh : 0 < h)
    (hd : ∀ x ∈ Set.Icc a b, (fwdDiff h)^[M+1] f x = 0) :
    ∃ P : ℝ[X], P.natDegree ≤ M ∧ ∀ k : ℕ, a + k*h ≤ b →
      f (a + k*h) = P.eval (a + k*h) := by
  let v := mesh M a h
  have hv : Set.InjOn v (↑(univ : Finset (Fin (M+1)))) := (mesh_injective M a hh).injOn
  let P := Lagrange.interpolate univ v (f ∘ v)
  have hp : P.natDegree ≤ M := natDegree_le_of_degree_le (by
    simpa only [card_univ,Fintype.card_fin,Nat.add_sub_cancel] using
      Lagrange.degree_interpolate_le (f ∘ v) hv)
  refine ⟨P,hp,grid_agreement hh hp ?_ hd⟩
  exact fun i => (Lagrange.eval_interpolate_at_node (f ∘ v) hv (mem_univ i)).symm

end SupportInterpolation
#print axioms SupportInterpolation.grid_polynomial
