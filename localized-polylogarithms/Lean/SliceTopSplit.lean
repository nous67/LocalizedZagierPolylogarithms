import SliceTopCoordinates

/-!
# Complex linear change to the paired coordinates
-/
noncomputable section
open MvPolynomial
open scoped Classical
namespace SliceTop
variable {R B : Type*}
set_option maxHeartbeats 1800000

def splitLinear : (Axis R B → ℂ) →ₗ[ℂ] (Axis R B → ℂ) where
  toFun x j := eval x (splitPoly j)
  map_add' x y := by
    funext j
    rcases j with j|⟨j,_|_⟩ <;> simp [splitPoly] <;> ring
  map_smul' c x := by
    funext j
    rcases j with j|⟨j,_|_⟩ <;> simp [splitPoly] <;> ring

theorem splitLinear_injective : Function.Injective (splitLinear (R := R) (B := B)) := by
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro x h
  funext i
  rcases i with j|⟨j,b⟩
  · simpa [splitLinear,splitPoly] using congrFun h (.inl j)
  · have hp := congrFun h (.inr (j,false))
    have hm := congrFun h (.inr (j,true))
    simp [splitLinear,splitPoly] at hp hm
    cases b
    · simp only [Pi.zero_apply]
      linear_combination (hp + hm)/2
    · apply mul_left_cancel₀ Complex.I_ne_zero
      simp only [Pi.zero_apply,mul_zero]
      linear_combination (hp - hm)/2

variable [Fintype R] [Fintype B]

def splitComplex : (Axis R B → ℂ) ≃L[ℂ] (Axis R B → ℂ) :=
  (LinearEquiv.ofBijective splitLinear ⟨splitLinear_injective,
    LinearMap.injective_iff_surjective.mp splitLinear_injective⟩).toContinuousLinearEquiv

theorem splitComplex_apply (x : Axis R B → ℂ) (i : Axis R B) :
    splitComplex x i = eval x (splitPoly i) := rfl

theorem splitComplex_ofReal (t : Axis R B → ℝ) :
    splitComplex (fun i => (t i : ℂ)) = splitTotal t := rfl

end SliceTop
#print axioms SliceTop.splitLinear_injective
#print axioms SliceTop.splitComplex
#print axioms SliceTop.splitComplex_ofReal
