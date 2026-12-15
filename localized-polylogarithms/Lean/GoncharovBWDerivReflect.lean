import GoncharovBWDerivInv

/-!
# Reflection from the global Bloch–Wigner differential

The sum with the reflected argument has zero derivative on the complex
plane punctured at zero and one. The real midpoint gives its value by
conjugation. Conjugation also treats both exceptional arguments.
-/
noncomputable section
open ZagierIntegral Set
open scoped ComplexConjugate
namespace GoncharovBW
set_option maxHeartbeats 1600000

theorem D_ofReal (x : ℝ) : globalPeriod 2 (x:ℂ) = 0 := by
  have he := globalPeriod_conj 2 (x:ℂ)
  rw [Complex.conj_ofReal] at he
  norm_num at he
  linarith

theorem D_reflect_of (hd : ∀ {w : ℂ}, w ≠ 0 → w ≠ 1 →
    HasFDerivAt (globalPeriod 2) (dBW w) w) (z : ℂ) :
    globalPeriod 2 (1-z) = -globalPeriod 2 z := by
  have h0 : globalPeriod 2 0 = 0 := by simpa only [Complex.ofReal_zero] using D_ofReal 0
  have h1 : globalPeriod 2 1 = 0 := by simpa only [Complex.ofReal_one] using D_ofReal 1
  by_cases hz : z = 0
  · simp [hz,h0,h1]
  by_cases hz' : z = 1
  · simp [hz',h0,h1]
  let S : Set ℂ := ({0,1} : Set ℂ)ᶜ
  let f := fun w : ℂ => globalPeriod 2 (1-w) + globalPeriod 2 w
  have hu (w : ℂ) (hw : w ∈ S) : HasFDerivAt f (0 : ℂ →L[ℝ] ℝ) w := by
    have hp : w ≠ 0 ∧ w ≠ 1 := by simpa [S] using hw
    have he := hd (sub_ne_zero.mpr hp.2.symm) (by simpa using hp.1)
    have ht : HasFDerivAt (fun t : ℂ => 1-t) (-(ContinuousLinearMap.id ℝ ℂ)) w :=
      (hasFDerivAt_id w).const_sub 1
    have hr : (dBW (1-w)).comp (-(ContinuousLinearMap.id ℝ ℂ)) = -dBW w := by
      ext t
      exact dBW_reflect w t
    have hf := (he.comp w ht).add (hd hp.1 hp.2)
    rw [hr,neg_add_cancel] at hf
    exact hf
  have ho : IsOpen S := ((Set.finite_singleton (1:ℂ)).insert 0).isClosed.isOpen_compl
  have hr : 1 < Module.rank ℝ ℂ := by rw [Complex.rank_real_complex]; exact Nat.one_lt_ofNat
  have hc : IsPreconnected S :=
    (((Set.finite_singleton (1:ℂ)).insert 0).countable.isConnected_compl_of_one_lt_rank hr).isPreconnected
  have hdiff : DifferentiableOn ℝ f S := fun w hw => (hu w hw).differentiableAt.differentiableWithinAt
  have ha : z ∈ S := by simp [S,hz,hz']
  have hb : (1/2:ℂ) ∈ S := by norm_num [S]
  have he := ho.is_const_of_fderiv_eq_zero hc hdiff (fun w hw => (hu w hw).fderiv) ha hb
  have hm : globalPeriod 2 (1/2) = 0 := by simpa using D_ofReal (1/2)
  unfold f at he
  rw [show (1:ℂ)-1/2 = 1/2 by norm_num,hm,add_zero] at he
  exact eq_neg_of_add_eq_zero_left he

end GoncharovBW
#print axioms GoncharovBW.D_ofReal
#print axioms GoncharovBW.D_reflect_of
