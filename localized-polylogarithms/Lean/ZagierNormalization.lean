import ZagierLiterature

/-!
# Rational normalizations of the comparison

A nonzero rational multiple of the Bernoulli period, even with
weight-dependent sign, is sufficient. This says nothing about additive
logarithmic corrections to the period function.
-/
noncomputable section
open NumberField PeriodCriterion ZagierIntegral
open scoped Classical
namespace BBDR
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 240000

variable (F : Type) [Field F] [NumberField F] (i : ℕ)
    {K : Type} [AddCommGroup K] [Module ℚ K]
    (k : Module.Basis (Place F (i+2)) ℚ K) (r : K →ₗ[ℚ] All F)
    (hp : ∀ y, Parity F i (r y))
    (hl : LinearIndependent ℝ (fun j => r (k j)))
    (p : AnalyticValue (i+2)) (g : Quot F i →+ K)
    (c : ℚ) (hc : c ≠ 0)
    (h : ∀ z : Cycle F i, r (g (mk F i z)) = (c:ℝ) • evaluate F i p z.val)

def normalized : Input F i where
  K := K
  k := k
  regulator := r
  parity := hp
  lattice := hl
  poly := p
  ψ := (((i+1).factorial : ℚ) / c) • g
  formula z := by
    rw [AddMonoidHom.smul_apply,map_smul,h,← Rat.cast_smul_eq_qsmul ℝ,smul_smul,
      Rat.cast_div,Rat.cast_natCast,div_mul_cancel₀ _ (Rat.cast_ne_zero.mpr hc)]

end BBDR

#print axioms BBDR.normalized
