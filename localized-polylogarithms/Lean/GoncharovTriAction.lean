import GoncharovPolySpecialize

/-!
# The weight-three differential on the full cut

The first summand evaluates the mixed tensor directly against a
weight-two period and an imaginary logarithmic derivative. The second
cuts its weight-two component once more and evaluates a pair of
logarithms. Both evaluations are rationally linear on the full tensor
space. The coefficient one third belongs to the second summand.
-/
noncomputable section
open scoped TensorProduct
open GoncharovCut GoncharovCut.Presentation GoncharovCut.Presentation.Spec
namespace GoncharovBW
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 3600

variable {K : Type} [Field K]

private def triPair (a b : Full.V (W K) →ₗ[ℚ] ℝ) : Full.Square (W K) →ₗ[ℚ] ℝ :=
  TensorProduct.lift ((LinearMap.mul ℚ ℝ).compl₁₂ a b)

private theorem triPair_wedge (a b : Full.V (W K) →ₗ[ℚ] ℝ) (u v : Full.V (W K)) :
    triPair a b (Full.wedge u v) = a u * b v - a v * b u := by
  rw [Full.wedge,map_sub]
  rfl

variable [Infinite K] (L : Full.G K →ₗ[ℚ] ℝ) (M : Full.G K →ₗ[ℚ] ℂ) (D : Space (W K) →ₗ[ℚ] ℝ)

def triLogPair : Space (W K) →ₗ[ℚ] ℝ :=
  let π := LinearMap.snd ℚ (Space (W K)) (Full.G K)
  let R := (Complex.reLm.restrictScalars ℚ).comp M
  (triPair (L.comp π) (R.comp π)).comp (Full.descend (W K) (fullCompatible K))

theorem triLogPair_poly (x : K) :
    triLogPair L M ((formal K).poly 2 x) =
      -(L (Full.log (1-x)) * (M (Full.log x)).re -
        L (Full.log x) * (M (Full.log (1-x))).re) := by
  change triLogPair L M (-cor (W K) [1,0,x]) = _
  rw [map_neg,triLogPair,LinearMap.comp_apply,Full.descend_cor,
    Full.cut_two (W K) (Arel_le_W K),triPair_wedge]
  rfl

def triAction : Full.Square (W K) →ₗ[ℚ] ℝ :=
  let π := LinearMap.snd ℚ (Space (W K)) (Full.G K)
  let ρ := LinearMap.fst ℚ (Space (W K)) (Full.G K)
  let I := (Complex.imLm.restrictScalars ℚ).comp M
  triPair (I.comp π) (D.comp ρ) +
    (1/3:ℝ) • triPair (L.comp π) ((triLogPair L M).comp ρ)

theorem triAction_w (u : Full.G K) (v : Space (W K)) :
    triAction L M D (w K u v) =
      (M u).im * D v + 1/3 * (L u * triLogPair L M v) := by
  simp only [triAction,w,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul,
    triPair_wedge,LinearMap.comp_apply,LinearMap.fst_apply,LinearMap.snd_apply,
    map_zero,mul_zero,sub_zero]
  rfl

theorem triAction_poly (x : K) :
    triAction L M D (Full.descend (W K) (fullCompatible K) ((formal K).poly 3 x)) =
      -D ((formal K).poly 2 x) * (M (Full.log x)).im +
        1/3 * L (Full.log x) * (L (Full.log (1-x)) * (M (Full.log x)).re -
          L (Full.log x) * (M (Full.log (1-x))).re) := by
  by_cases hx : x = 0
  · subst x
    rw [formal_poly_at_zero K 1]
    simp
  rw [fullCut_poly_three K x hx,map_neg,triAction_w,triLogPair_poly]
  ring

end GoncharovBW
#print axioms GoncharovBW.triLogPair_poly
#print axioms GoncharovBW.triAction_w
#print axioms GoncharovBW.triAction_poly
