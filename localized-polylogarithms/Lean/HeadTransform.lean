import HeadSplit
import WeightedDensity

/-!
# The head integral as a Euclidean Fourier transform

The real coordinate identification preserves Lebesgue volume exactly.
The finite-dimensional change of frequency is recorded through its
pairing identity, including the sign in the convention for the Fourier
transform. The Euclidean support and Lipschitz bounds are independent of
the other free variables as long as they lie on their supports.
-/

noncomputable section
open NumberField MeasureTheory Finset WeightFive.FourierCount
open scoped Classical FourierTransform InnerProductSpace
namespace HeadTransform
open GlobalSieve MainData

variable {ι : Type*} [Fintype ι]

theorem norm_ofLp_le (v : EuclideanSpace ℝ ι) : ‖WithLp.ofLp v‖ ≤ ‖v‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg v)).mpr fun j => PiLp.norm_apply_le v j

theorem norm_bound (v : EuclideanSpace ℝ ι) {R : ℝ} (hr : 0 ≤ R) (hv : ‖WithLp.ofLp v‖ ≤ R) :
    ‖v‖ ≤ ((Fintype.card ι:ℝ)+1)*R := by
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [EuclideanSpace.norm_sq_eq,mul_pow]
  calc
    _ ≤ ∑ _j : ι, R^2 := sum_le_sum fun j _ =>
      pow_le_pow_left₀ (norm_nonneg _) ((pi_norm_le_iff_of_nonneg hr).mp hv j) _
    _ = (Fintype.card ι : ℝ) * R^2 := by rw [sum_const, card_univ, nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (by nlinarith [Nat.cast_nonneg (α := ℝ) (Fintype.card ι)])
      (sq_nonneg _)

variable {F : Type} [Field F] [NumberField F] {C : Type*} [Fintype C]
  {P : Family (Axis F) C} {k : ℕ} {T : Finset C} {L : ℝ}

def density (x : Test F P k T L) (u : Fin k → Axis F → ℝ)
    (v : EuclideanSpace ℝ (Axis F)) : ℂ := WeightedDensity.value x u (WithLp.ofLp v)

theorem slice (H : ℝ) (s : ℕ) (a : 𝓞 F) (x : Test F P k T L)
    (u : Fin k → Axis F → ℝ) (B : EuclideanSpace ℝ (Axis F) ≃L[ℝ] EuclideanSpace ℝ (Axis F))
    (hB : ∀ β v : Axis F → ℝ, -⟪WithLp.toLp 2 v, B (WithLp.toLp 2 β)⟫_ℝ =
      RealShift.dual F β ((RealShift.coeff H s a * ∏ j, TileApprox.chart F (u j)) *
        TileApprox.chart F v)) (β : Axis F → ℝ) :
    HeadSplit.slice H s a x β u = 𝓕 (density x u) (B (WithLp.toLp 2 β)) := by
  rw [HeadSplit.slice, WeightedDensity.integral, Real.fourierIntegral_eq,
    ← (EuclideanSpace.volume_preserving_measurableEquiv (Axis F)).symm.integral_comp']
  refine integral_congr_ae (ae_of_all _ fun v => ?_)
  simp only [EuclideanSpace.coe_measurableEquiv_symm, density, WithLp.ofLp_toLp,
    Circle.smul_def, Real.fourierChar_apply, hB, smul_eq_mul, DisplacedPhase.phase]
  rw [mul_comm]

variable (x : Test F P k T L) {u : Fin k → Axis F → ℝ}

theorem support (u : Fin k → Axis F → ℝ) (v : EuclideanSpace ℝ (Axis F))
    (hv : ((Fintype.card (Axis F):ℝ)+1)*P.R < ‖v‖) : density x u v = 0 := by
  apply WeightedDensity.off
  intro h
  exact hv.not_ge (norm_bound v P.hR (P.bound _ _ h))

theorem compact (u : Fin k → Axis F → ℝ) : HasCompactSupport (density x u) := by
  apply HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall 0 (((Fintype.card (Axis F):ℝ)+1) * P.R))
  intro v hv
  rw [Metric.mem_closedBall,dist_zero_right]
  exact le_of_not_gt fun h => hv (support x u v h)

variable (hu : ∀ r, u r ∈ P.Z (x.j r)) (hL : 0 ≤ L)
include hu

theorem norm (v : EuclideanSpace ℝ (Axis F)) : ‖density x u v‖ ≤ P.B :=
  WeightedDensity.norm x hu _

include hL

theorem continuous : Continuous (density x u) :=
  (WeightedDensity.continuous x hu hL).comp (PiLp.continuous_ofLp 2 (fun _ => ℝ))

theorem lip (v z : EuclideanSpace ℝ (Axis F)) :
    ‖density x u v - density x u z‖ ≤ ((P.L:ℝ) + P.B*L) * ‖v-z‖ := by
  refine (WeightedDensity.lip x hu hL (WithLp.ofLp v) (WithLp.ofLp z)).trans
    (mul_le_mul_of_nonneg_left ?_ (add_nonneg (by positivity) (mul_nonneg P.hB hL)))
  rw [dist_eq_norm, ← WithLp.ofLp_sub]
  exact norm_ofLp_le _

theorem integrable : Integrable (density x u) volume :=
  (continuous x hu hL).integrable_of_hasCompactSupport (compact x u)

end HeadTransform
#print axioms HeadTransform.norm_ofLp_le
#print axioms HeadTransform.norm_bound
#print axioms HeadTransform.slice
#print axioms HeadTransform.support
#print axioms HeadTransform.compact
#print axioms HeadTransform.norm
#print axioms HeadTransform.continuous
#print axioms HeadTransform.lip
#print axioms HeadTransform.integrable
