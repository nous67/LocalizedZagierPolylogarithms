import JointContinuous

/-!
# The affine change in the eliminated head

Work in Euclidean integral-basis coordinates. Restriction to an output set
is therefore a set integral with the inverse determinant of multiplication.
-/
noncomputable section
open NumberField Finset Filter MeasureTheory WeightFive.FourierCount
open NumberField.mixedEmbedding (mixedSpace normAtPlace)
open scoped Classical Topology
namespace JointDelta
open GlobalSieve MainData CenterFamily HeadGeometry PairedOne JointPhysical
set_option maxHeartbeats 3600000
set_option synthInstance.maxHeartbeats 250000

variable {F : Type} [Field F] [NumberField F] {C : Type*}
  (P : Family (Axis F) C) {k l m : ℕ}

private theorem cancel {c b : mixedSpace F} (h : b*c = 1) (x : E F) :
    action b (action c x) = x := by
  rw [action_apply,action_apply,ContinuousLinearEquiv.apply_symm_apply,← mul_assoc,h,one_mul,
    ContinuousLinearEquiv.symm_apply_apply]

def change (c : mixedSpace F) (hc : ∀ ν, normAtPlace ν c ≠ 0) : E F ≃L[ℝ] E F where
  toFun := action c
  invFun := action (reciprocal c)
  map_add' := map_add _
  map_smul' := map_smul _
  left_inv := cancel (reciprocal_mul hc)
  right_inv := cancel ((mul_comm _ _).trans (reciprocal_mul hc))
  continuous_toFun := (action c).continuous
  continuous_invFun := (action (reciprocal c)).continuous

theorem det_ne (c : mixedSpace F) (hc : ∀ ν, normAtPlace ν c ≠ 0) : (action c).det ≠ 0 :=
  (LinearEquiv.isUnit_det' (change c hc).toLinearEquiv).ne_zero

theorem affine (i : C) (c : mixedSpace F) (hc : ∀ ν, normAtPlace ν c ≠ 0)
    (a : E F) (φ : Vec F → ℂ) (U : Set (E F)) (hu : MeasurableSet U) :
    (∫ x, if a + action c (WithLp.toLp 2 x) ∈ U then φ x else 0 ∂P.μ i) =
      ∫ v in U, (|(action c).det|⁻¹ : ℝ) *
        ((P.ρ i (WithLp.ofLp (action (reciprocal c) (v - a))) : ℂ) *
          φ (WithLp.ofLp (action (reciprocal c) (v - a)))) := by
  let g : E F → ℂ := fun v =>
    (P.ρ i (WithLp.ofLp (action (reciprocal c) (v - a))) : ℂ) *
    φ (WithLp.ofLp (action (reciprocal c) (v - a)))
  let f := U.indicator g
  have he := HeadSpectrum.integral_comp (change c hc) (fun v => f (a+v))
  rw [integral_add_left_eq_self,Complex.real_smul] at he
  rw [WeightedDensity.integrate P i, ← (EuclideanSpace.volume_preserving_measurableEquiv (Axis F)).integral_comp',
    integral_const_mul,← integral_indicator hu]
  refine Eq.trans ?_ he
  refine integral_congr_ae (ae_of_all _ fun v => ?_)
  change (P.ρ i (WithLp.ofLp v) : ℂ) * (if a + action c v ∈ U then φ (WithLp.ofLp v) else 0) =
    U.indicator g (a + action c v)
  unfold Set.indicator g
  simp only [add_sub_cancel_left,cancel (reciprocal_mul hc)]
  split_ifs <;> simp

end JointDelta
#print axioms JointDelta.det_ne
#print axioms JointDelta.affine
