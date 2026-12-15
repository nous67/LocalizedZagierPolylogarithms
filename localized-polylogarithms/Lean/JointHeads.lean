import WeightedDensity
import HeadGeometry

/-!
# The two head coordinates after elimination

Passing from head probability measures in integral coordinates to
Euclidean volumes multiplies by the two head densities. The normalization
of Euclidean volume requires no further Jacobian.
-/
noncomputable section
open NumberField MeasureTheory WeightFive.FourierCount
namespace JointHeads
open GlobalSieve HeadGeometry
variable {F : Type} [Field F] [NumberField F] {C : Type*}

theorem pair (P : Family (Axis F) C) (i j : C)
    (f g : (Axis F → ℝ) → ℂ) (h : E F → E F → ℂ) :
    (∫ x, ∫ y, f x * g y * h (WithLp.toLp 2 x) (WithLp.toLp 2 y) ∂P.μ j ∂P.μ i) =
      ∫ x : E F, ∫ y : E F, ((P.ρ i (WithLp.ofLp x):ℂ) * f (WithLp.ofLp x)) *
        ((P.ρ j (WithLp.ofLp y):ℂ) * g (WithLp.ofLp y)) * h x y := by
  rw [WeightedDensity.integrate P i,
    ← (EuclideanSpace.volume_preserving_measurableEquiv (Axis F)).symm.integral_comp']
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  dsimp only
  rw [WeightedDensity.integrate P j, ← integral_const_mul,
    ← (EuclideanSpace.volume_preserving_measurableEquiv (Axis F)).symm.integral_comp']
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  simp only [EuclideanSpace.coe_measurableEquiv_symm, WithLp.ofLp_toLp]
  ring

end JointHeads
#print axioms JointHeads.pair
