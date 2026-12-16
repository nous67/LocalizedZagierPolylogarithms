import KroneckerGamma

/-! Self-dual theta data determine a completed Mellin transform.
Mathlib supplies the analytic continuation and functional equation. -/
noncomputable section
open Filter Asymptotics Set MeasureTheory
namespace HigherKronecker.Analytic
set_option maxHeartbeats 1500000

structure Theta where
  f : ℝ → ℂ
  integrable : LocallyIntegrableOn f (Ioi 0)
  inversion : ∀ t : ℝ, 0 < t → f (1/t) = (t:ℂ) * f t
  rapid : ∀ r : ℝ, (fun t => f t - 1) =O[atTop] (fun t : ℝ => t ^ r)

namespace Theta
variable (T : Theta)

def pair : WeakFEPair ℂ where
  f := T.f
  g := T.f
  k := 1
  ε := 1
  f₀ := 1
  g₀ := 1
  hf_int := T.integrable
  hg_int := T.integrable
  hk := zero_lt_one
  hε := one_ne_zero
  h_feq t ht := by simpa using T.inversion t ht
  hf_top := T.rapid
  hg_top := T.rapid

theorem symmetry (s : ℂ) : T.pair.Λ (1-s) = T.pair.Λ s := by
  have h : T.pair.symm = T.pair := by simp [pair,WeakFEPair.symm]
  have e := T.pair.functional_equation s
  rw [h] at e
  simpa only [show T.pair.k = 1 from rfl,show T.pair.ε = 1 from rfl,Complex.ofReal_one,one_smul]
    using e

theorem mellin_value (s : ℂ) (hs : 1 < s.re) :
    HasMellin (fun t => T.f t - 1) s (T.pair.Λ s) := T.pair.hasMellin hs

/-- w is the multiplicity of generators in the partial zeta series. -/
def completed (w : ℝ) (s : ℂ) := T.pair.Λ s / (w:ℂ)

def scale (D : ℝ) := Real.sqrt D / (2 * Real.pi)

def zeta (w D : ℝ) := uncomplete (T.completed w) (scale D)

theorem regular (w : ℝ) (m : ℕ) (hm : 0 < m) :
    DifferentiableAt ℂ (T.completed w) (-(m:ℂ)) := by
  have hz : -(m:ℂ) ≠ 0 := neg_ne_zero.mpr (by exact_mod_cast hm.ne')
  have ho : -(m:ℂ) ≠ (T.pair.k:ℂ) := by
    intro e
    have h := congrArg Complex.re e
    simp [show T.pair.k = 1 from rfl] at h
    linarith [(Nat.cast_nonneg (α := ℝ) m)]
  exact (T.pair.differentiableAt_Λ (Or.inl hz) (Or.inl ho)).div_const _

theorem completed_values (w : ℝ) (m : ℕ) :
    T.completed w (↑(m+1:ℕ)) = T.completed w (-(m:ℂ)) := by
  unfold completed
  rw [show (↑(m+1:ℕ):ℂ) = 1 - -(m:ℂ) by push_cast; ring,T.symmetry]

theorem zero (w : ℝ) {D : ℝ} (hD : 0 < D) (m : ℕ) (hm : 0 < m) :
    T.zeta w D (-(m:ℂ)) = 0 :=
  (at_negative _ (by unfold scale; positivity : 0 < scale D) m (T.regular w m hm)).1

theorem factor {D : ℝ} (hD : 0 < D) (m : ℕ) :
    (scale D)⁻¹^(2*m+1) =
      (2*Real.pi)^(2*(m+1)-1) * D ^ ((1:ℝ)/2 - (m+1:ℕ)) := by
  have hsq : 0 < Real.sqrt D := Real.sqrt_pos.mpr hD
  have e : Real.sqrt D ^ (2*m+1) = D^m * Real.sqrt D := by
    rw [pow_succ,pow_mul,Real.sq_sqrt hD.le]
  rw [scale,inv_div,div_pow,e,show 2*(m+1)-1 = 2*m+1 by omega,
    Real.rpow_sub_natCast hD.ne',← Real.sqrt_eq_rpow,pow_succ D m]
  field_simp
  rw [Real.sq_sqrt hD.le]

theorem functional_value (w : ℝ) {D : ℝ} (hD : 0 < D) (m : ℕ) (hm : 0 < m) :
    (T.zeta w D (↑(m+1:ℕ))).re =
      (-1:ℝ)^m * (2*Real.pi)^(2*(m+1)-1) * D ^ ((1:ℝ)/2 - (m+1:ℕ)) /
        (m.factorial:ℝ)^2 * (deriv (T.zeta w D) (-(m:ℂ))).re := by
  have he := gamma_equation (T.completed w) (by unfold scale; positivity : 0 < scale D)
    m (T.regular w m hm) (T.completed_values w m)
  let c := (-1:ℝ)^m * (scale D)⁻¹^(2*m+1) / (m.factorial:ℝ)^2
  have hc : T.zeta w D (↑(m+1:ℕ)) = (c:ℂ) * deriv (T.zeta w D) (-(m:ℂ)) := by
    unfold c zeta
    push_cast at he ⊢
    exact he
  rw [hc,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  unfold c
  rw [factor hD,← mul_assoc]

end Theta
end HigherKronecker.Analytic
#print axioms HigherKronecker.Analytic.Theta.symmetry
#print axioms HigherKronecker.Analytic.Theta.mellin_value
#print axioms HigherKronecker.Analytic.Theta.zero
#print axioms HigherKronecker.Analytic.Theta.functional_value
