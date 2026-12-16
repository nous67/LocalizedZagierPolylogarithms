import CrossedCenters

/-! Pointwise replacement of the three factors by their principal parts.
The coefficient 7 comes from the three telescoping errors, with losses
4, 2 and 1 respectively. -/
noncomputable section
open Finset
open scoped Classical
set_option maxHeartbeats 1200000
namespace ArithmeticLocalization.Centers

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    {a b c : R}

variable {s : Finset M} {u v w u₀ v₀ w₀ : M → ℂ} {A B C D : ℝ}

def term (a b c : R) (u v w : M → ℂ) (x : M) :=
  u (a • x) * v (b • x) * w (c • x)

theorem bound (hab : IsCoprime a b) (hac : IsCoprime a c) (hbc : IsCoprime b c)
    (ha : 0 ≤ A) (hb : 0 ≤ B) (hc : 0 ≤ C) (hu : energy s a u ≤ A^2)
    (hv : energy s b v ≤ B^2) (hw : energy s c w ≤ C^2) :
    ‖∑ x ∈ s, term a b c u v w x‖ ≤ A * B * C := by
  refine (norm_sum_le _ _).trans ?_
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, mul_pow, mul_assoc]
  refine (three s hab hac hbc u v w).trans ?_
  have hn (r : R) (f : M → ℂ) : 0 ≤ energy s r f := sum_nonneg fun _ _ => sq_nonneg _
  exact mul_le_mul hu (mul_le_mul hv hw (hn c w) (sq_nonneg _))
    (mul_nonneg (hn b v) (hn c w)) (sq_nonneg _)

structure Estimate (s : Finset M) (a : R) (u u₀ : M → ℂ) (A D : ℝ) : Prop where
  main : energy s a u₀ ≤ A^2
  remainder : energy s a (u - u₀) ≤ D^2

theorem Estimate.total (e : Estimate s a u u₀ A D) (hd : 0 ≤ D) (h : D ≤ A) :
    energy s a u ≤ (2*A)^2 := by
  have step (z : M) : ‖u z‖^2 ≤ 2 * ‖(u - u₀) z‖^2 + 2 * ‖u₀ z‖^2 := by
    have h₁ : ‖u z‖ ≤ ‖(u - u₀) z‖ + ‖u₀ z‖ := by
      simpa only [Pi.sub_apply, sub_add_cancel] using norm_add_le ((u - u₀) z) (u₀ z)
    nlinarith [sq_le_sq' (show -(‖(u - u₀) z‖ + ‖u₀ z‖) ≤ ‖u z‖ by
      exact le_trans (neg_nonpos.mpr (by positivity)) (norm_nonneg _)) h₁,
      sq_nonneg (‖(u - u₀) z‖ - ‖u₀ z‖)]
  refine (sum_le_sum (s := s.image (a • ·)) (fun z _ => step z)).trans ?_
  rw [sum_add_distrib, ← mul_sum, ← mul_sum]
  change 2 * energy s a (u - u₀) + 2 * energy s a u₀ ≤ _
  nlinarith [e.main, e.remainder]

theorem replacement (hab : IsCoprime a b) (hac : IsCoprime a c) (hbc : IsCoprime b c)
    (hd : 0 ≤ D) (h : D ≤ A) (hu : Estimate s a u u₀ A D)
    (hv : Estimate s b v v₀ A D) (hw : Estimate s c w w₀ A D) :
    ‖(∑ x ∈ s, term a b c u v w x) - ∑ x ∈ s, term a b c u₀ v₀ w₀ x‖ ≤ 7 * A^2 * D := by
  have ha := hd.trans h
  have hb : 0 ≤ 2 * A := by positivity
  have h₁ := bound hab hac hbc hd hb hb hu.remainder (hv.total hd h) (hw.total hd h)
  have h₂ := bound hab hac hbc ha hd hb hu.main hv.remainder (hw.total hd h)
  have h₃ := bound hab hac hbc ha ha hd hu.main hv.main hw.remainder
  have eq (x : M) : term a b c u v w x - term a b c u₀ v₀ w₀ x =
      term a b c (u-u₀) v w x + term a b c u₀ (v-v₀) w x + term a b c u₀ v₀ (w-w₀) x := by
    simp only [term, Pi.sub_apply]
    ring
  rw [← sum_sub_distrib]
  simp_rw [eq, sum_add_distrib]
  refine (norm_add_le _ _).trans ((add_le_add
    ((norm_add_le _ _).trans (add_le_add h₁ h₂)) h₃).trans ?_)
  exact le_of_eq (by ring)

end ArithmeticLocalization.Centers
#print axioms ArithmeticLocalization.Centers.replacement
