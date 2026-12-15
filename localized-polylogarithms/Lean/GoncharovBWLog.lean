import GoncharovBWEval
import GoncharovLocalTransfer

/-!
# Rational function logarithms at a regular point

On the subgroup of rational functions with finite nonzero evaluation, log norm
and logarithmic derivative are additive. We extend the two homomorphisms by
divisibility. Their values away from the regular subgroup will never be used.
-/

noncomputable section
open Filter GoncharovCut.Presentation
open scoped Classical Topology TensorProduct
namespace GoncharovBW
variable {F : Type} [Field F] (σ : F →+* ℂ) (z : ℂ)

theorem ev_one_sub (x : RatFunc F) (hx : ev σ x z ≠ 0) :
    ev σ (1-x) z = 1 - ev σ x z := by
  have hn : ev σ (-1) z = -1 := by
    rw [show (-1 : RatFunc F) = RatFunc.C (-1) by simp]
    rw [ev_C,map_neg,map_one]
  have hm : ev σ (-x) z = -ev σ x z := by
    simpa only [neg_one_mul, hn] using
      ev_mul_at σ z (-1) x (by rw [hn]; exact neg_ne_zero.mpr one_ne_zero) hx
  have hu : ev σ 1 z ≠ 0 := by simp
  have hv : ev σ (-x) z ≠ 0 := by rw [hm]; exact neg_ne_zero.mpr hx
  rw [sub_eq_add_neg]
  have he : ev σ (1 + -x) z = ev σ 1 z + ev σ (-x) z :=
    RatFunc.eval_add σ z (RatFunc.eval₂_denom_ne_zero hu) (RatFunc.eval₂_denom_ne_zero hv)
  rw [he,hm,ev_one,sub_eq_add_neg]

theorem deriv_one_sub (x : RatFunc F) (hx : ev σ x z ≠ 0) :
    deriv (ev σ (1-x)) z = -deriv (ev σ x) z := by
  have hxx := ev_differentiableAt σ z x hx
  have he : ev σ (1-x) =ᶠ[𝓝 z] fun w => 1 - ev σ x w := by
    filter_upwards [hxx.continuousAt.eventually_ne hx] with w hw
    exact ev_one_sub σ w x hw
  rw [he.deriv_eq,deriv_const_sub]

theorem deriv_mul_at (x y : RatFunc F) (hx : ev σ x z ≠ 0) (hy : ev σ y z ≠ 0) :
    deriv (ev σ (x*y)) z = deriv (ev σ x) z * ev σ y z + ev σ x z * deriv (ev σ y) z := by
  have hxx := ev_differentiableAt σ z x hx
  have hyy := ev_differentiableAt σ z y hy
  have he : ev σ (x*y) =ᶠ[𝓝 z] fun w => ev σ x w * ev σ y w := by
    filter_upwards [hxx.continuousAt.eventually_ne hx,hyy.continuousAt.eventually_ne hy]
      with w hw hw'
    exact ev_mul_at σ w x y hw hw'
  rw [he.deriv_eq]
  exact (hxx.hasDerivAt.mul hyy.hasDerivAt).deriv

theorem ev_inv_ne_zero (x : RatFunc F) (hx : ev σ x z ≠ 0) :
    ev σ x⁻¹ z ≠ 0 := by
  have h0 : x ≠ 0 := by intro h; exact hx (by simp [h])
  have hd : Polynomial.eval₂ σ z (RatFunc.denom x⁻¹) ≠ 0 := by
    intro he
    have dvd : RatFunc.denom x⁻¹ ∣ x.num := by
      have hdvd := RatFunc.denom_div_dvd x.denom x.num
      rw [← inv_div, RatFunc.num_div_denom] at hdvd
      exact hdvd
    have he' := Polynomial.eval₂_eq_zero_of_dvd_of_eval₂_eq_zero σ z dvd he
    exact hx (by simp [ev,RatFunc.eval,he'])
  have hm : ev σ (x⁻¹ * x) z = ev σ x⁻¹ z * ev σ x z :=
    RatFunc.eval_mul σ z hd (RatFunc.eval₂_denom_ne_zero hx)
  intro he
  rw [inv_mul_cancel₀ h0,ev_one,he,zero_mul] at hm
  exact one_ne_zero hm

private def regular : AddSubgroup (Additive (RatFunc F)ˣ) where
  carrier := {a | ev σ a.toMul.val z ≠ 0}
  zero_mem' := by change ev σ 1 z ≠ 0; simp
  add_mem' := by
    intro a b ha hb
    change ev σ (a.toMul.val * b.toMul.val) z ≠ 0
    rw [ev_mul_at σ z _ _ ha hb]
    exact mul_ne_zero ha hb
  neg_mem' := by
    intro a ha
    change ev σ ((a.toMul⁻¹ : (RatFunc F)ˣ) : RatFunc F) z ≠ 0
    rw [Units.val_inv_eq_inv_val]
    exact ev_inv_ne_zero σ z _ ha

private theorem exists_valuation {V : Type} [AddCommGroup V] [Module ℚ V]
    (g : RatFunc F → V) (hm : ∀ x y, ev σ x z ≠ 0 → ev σ y z ≠ 0 → g (x*y) = g x + g y) :
    ∃ L : Full.G (RatFunc F) →ₗ[ℚ] V, ∀ x : RatFunc F, ev σ x z ≠ 0 → L (Full.log x) = g x := by
  let U := regular σ z
  let T : U →+ V := AddMonoidHom.mk' (fun a => g a.val.toMul.val)
    (fun a b => hm _ _ a.property b.property)
  obtain ⟨L,hL⟩ := Spec.factor_through_image U.subtype T (fun a ha => by
    have he : a = 0 := Subtype.ext ha
    rw [he,map_zero])
  refine ⟨L.toIntLinearMap.liftBaseChange ℚ, ?_⟩
  intro x hx
  have h0 : x ≠ 0 := by intro h; exact hx (by simp [h])
  rw [Full.log,dif_pos h0,LinearMap.liftBaseChange_tmul,one_smul]
  exact hL ⟨Additive.ofMul (Units.mk0 x h0),hx⟩

private theorem norm_mul_at (x y : RatFunc F) (hx : ev σ x z ≠ 0) (hy : ev σ y z ≠ 0) :
    Real.log ‖ev σ (x*y) z‖ = Real.log ‖ev σ x z‖ + Real.log ‖ev σ y z‖ := by
  rw [ev_mul_at σ z _ _ hx hy,norm_mul,Real.log_mul (norm_ne_zero_iff.mpr hx)
    (norm_ne_zero_iff.mpr hy)]

private theorem quotient_mul_at (x y : RatFunc F) (hx : ev σ x z ≠ 0) (hy : ev σ y z ≠ 0) :
    deriv (ev σ (x*y)) z / ev σ (x*y) z =
      deriv (ev σ x) z / ev σ x z + deriv (ev σ y) z / ev σ y z := by
  rw [deriv_mul_at σ z _ _ hx hy,ev_mul_at σ z _ _ hx hy]
  field_simp

def logNorm : Full.G (RatFunc F) →ₗ[ℚ] ℝ :=
  Classical.choose (exists_valuation σ z (fun x => Real.log ‖ev σ x z‖) (norm_mul_at σ z))

def logDeriv : Full.G (RatFunc F) →ₗ[ℚ] ℂ :=
  Classical.choose (exists_valuation σ z (fun x => deriv (ev σ x) z / ev σ x z)
    (quotient_mul_at σ z))

theorem logNorm_log (x : RatFunc F) (hx : ev σ x z ≠ 0) :
    logNorm σ z (Full.log x) = Real.log ‖ev σ x z‖ :=
  Classical.choose_spec (exists_valuation σ z (fun x => Real.log ‖ev σ x z‖)
    (norm_mul_at σ z)) x hx

theorem logDeriv_log (x : RatFunc F) (hx : ev σ x z ≠ 0) :
    logDeriv σ z (Full.log x) = deriv (ev σ x) z / ev σ x z :=
  Classical.choose_spec (exists_valuation σ z (fun x => deriv (ev σ x) z / ev σ x z)
    (quotient_mul_at σ z)) x hx

end GoncharovBW

#print axioms GoncharovBW.logNorm_log
#print axioms GoncharovBW.logDeriv_log
#print axioms GoncharovBW.ev_one_sub
#print axioms GoncharovBW.deriv_one_sub
