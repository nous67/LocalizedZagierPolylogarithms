import GoncharovTensorContract

/-!
# Contraction by log absolute value at an infinite place

The logarithm of the usual complex modulus is additive on the
multiplicative group. Successive extension of scalars gives a real
linear form on the canonical logarithm space.
-/
noncomputable section
open NumberField DirectSymbol
open scoped TensorProduct
namespace GoncharovTensor
set_option maxHeartbeats 1800000

variable (F : Type) [Field F] (σ : InfinitePlace F)

def logHom : Additive Fˣ →+ ℝ where
  toFun u := Real.log ‖σ.embedding (u.toMul : F)‖
  map_zero' := by
    change Real.log ‖σ.embedding (1:F)‖ = 0
    rw [map_one,norm_one,Real.log_one]
  map_add' u v := by
    change Real.log ‖σ.embedding ((u.toMul:F) * (v.toMul:F))‖ = _
    rw [map_mul,norm_mul,Real.log_mul]
    · exact norm_ne_zero_iff.mpr ((map_ne_zero _).mpr u.toMul.ne_zero)
    · exact norm_ne_zero_iff.mpr ((map_ne_zero _).mpr v.toMul.ne_zero)

def placeLog : RealLog F →ₗ[ℝ] ℝ :=
  ((logHom F σ).toIntLinearMap.liftBaseChange ℚ).liftBaseChange ℝ

theorem placeLog_apply (x : F) (hx : x ≠ 0) :
    placeLog F σ (logValue (canonical F) x) = Real.log ‖σ.embedding x‖ := by
  rw [canonical_apply hx]
  change (1:ℝ) • ((1:ℚ) • Real.log ‖σ.embedding x‖) = _
  rw [one_smul,one_smul]

theorem placeLog_all (x : F) :
    placeLog F σ (logValue (canonical F) x) = Real.log ‖σ.embedding x‖ := by
  by_cases hx : x = 0
  · subst x
    simp [logValue]
  exact placeLog_apply F σ x hx

theorem contract_log (r s : ℕ) (h : s ≤ r) (x : F) :
    contract (placeLog F σ) r s (pure r (logValue (canonical F) x)) =
      Real.log ‖σ.embedding x‖ ^ (r-s) • pure s (logValue (canonical F) x) := by
  rw [contract_pure _ _ _ h,placeLog_all]

end GoncharovTensor
#print axioms GoncharovTensor.logHom
#print axioms GoncharovTensor.placeLog
#print axioms GoncharovTensor.placeLog_apply
#print axioms GoncharovTensor.placeLog_all
#print axioms GoncharovTensor.contract_log
