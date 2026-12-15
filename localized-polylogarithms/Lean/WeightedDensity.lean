import MainData
import FourierCount

/-!
# The conditional density in the first free variable

Freezing the other coordinates turns a coupled test into a function
on the first support. Multiplication by its density extends that
function globally, with the original Lipschitz loss and one term
from variation of the density. The extension uses no regularity of
the test away from its prescribed supports.
-/
noncomputable section
open NumberField Filter MeasureTheory WeightFive.FourierCount
open scoped Classical
namespace WeightedDensity
open GlobalSieve MainData

section Density

variable {J C : Type*} [Fintype J] (P : Family J C) (i : C)

theorem rho_integrable : Integrable (P.ρ i) volume := by
  apply (P.lip i).continuous.integrable_of_hasCompactSupport
  apply HasCompactSupport.of_support_subset_isCompact (P.compact i)
  intro v hv
  exact Classical.byContradiction fun h => hv (P.off i v h)

/-- Nonnegativity holds pointwise, including at the boundary. -/
theorem nonneg (v : J → ℝ) : 0 ≤ P.ρ i v := by
  have he : ∀ᵐ z ∂volume, 0 ≤ P.ρ i z := by
    apply ae_nonneg_of_forall_setIntegral_nonneg (rho_integrable P i)
    intro s hs _
    rw [← P.density i s hs]
    exact ENNReal.toReal_nonneg
  have hc : IsClosed {z | 0 ≤ P.ρ i z} := isClosed_le continuous_const (P.lip i).continuous
  exact hc.closure_eq.le (Measure.dense_of_ae he v)

theorem measure_eq :
    P.μ i = volume.withDensity (fun v => ENNReal.ofReal (P.ρ i v)) := by
  letI := P.prob i
  ext s hs
  rw [withDensity_apply _ hs, ← ofReal_integral_eq_lintegral_ofReal
    (rho_integrable P i).integrableOn (ae_of_all _ (nonneg P i)),
    ← P.density i s hs, ofReal_measureReal]

theorem integrate (f : (J → ℝ) → ℂ) :
    (∫ v, f v ∂P.μ i) = ∫ v, (P.ρ i v : ℂ) * f v := by
  rw [measure_eq P i,integral_withDensity_eq_integral_toReal_smul
    (P.lip i).continuous.measurable.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (ae_of_all _ fun v => ?_)
  simp only [ENNReal.toReal_ofReal (nonneg P i v),Complex.real_smul]

theorem rho_bound (v : J → ℝ) : ‖(P.ρ i v : ℂ)‖ ≤ P.B := by
  rw [Complex.norm_real,Real.norm_of_nonneg (nonneg P i v)]
  exact P.upper i v

end Density

variable {F : Type} [Field F] [NumberField F] {C : Type*} [Fintype C]
  {P : Family (Axis F) C} {k : ℕ} {T : Finset C} {L : ℝ}
  (x : Test F P k T L) {u : Fin k → Axis F → ℝ}

def value (u : Fin k → Axis F → ℝ) (v : Axis F → ℝ) : ℂ :=
  (P.ρ x.i v : ℂ) * x.Z (fun r => r.elim v u)

theorem off (u : Fin k → Axis F → ℝ) {v : Axis F → ℝ} (hv : v ∉ P.Z x.i) :
    value x u v = 0 := by simp only [value,P.off _ _ hv,Complex.ofReal_zero,zero_mul]

theorem support (u : Fin k → Axis F → ℝ) :
    Function.support (value x u) ⊆ Metric.closedBall 0 P.R := by
  intro v hv
  have hm : v ∈ P.Z x.i := Classical.byContradiction fun h => hv (off x u h)
  rw [Metric.mem_closedBall,dist_zero_right]
  exact P.bound _ _ hm

theorem compact (u : Fin k → Axis F → ℝ) : HasCompactSupport (value x u) :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall _ _) (support x u)

theorem integral (u : Fin k → Axis F → ℝ) (φ : (Axis F → ℝ) → ℂ) :
    (∫ v, x.Z (fun r => r.elim v u) * φ v ∂P.μ x.i) =
      ∫ v, value x u v * φ v := by
  rw [integrate P x.i]
  simp only [value,mul_assoc]

variable (hu : ∀ r, u r ∈ P.Z (x.j r))

include hu

private theorem supported {v : Axis F → ℝ} (hv : v ∈ P.Z x.i) :
    ∀ r : Option (Fin k), r.elim v u ∈ P.Z (BlockIntegral.label x.i x.j r) := by
  rintro (_|r)
  · exact hv
  · exact hu r

theorem norm (v : Axis F → ℝ) : ‖value x u v‖ ≤ P.B := by
  by_cases hv : v ∈ P.Z x.i
  · rw [value,norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (x.norm _ (supported x hu hv))).trans
      (rho_bound P _ _)
  · rw [off x u hv,norm_zero]
    exact P.hB

variable (hL : 0 ≤ L)
include hL

private theorem test_lip {v z : Axis F → ℝ} (hv : v ∈ P.Z x.i) (hz : z ∈ P.Z x.i) :
    ‖x.Z (fun r => r.elim v u) - x.Z (fun r => r.elim z u)‖ ≤ L * dist v z := by
  refine (x.lip _ (supported x hu hv) _ (supported x hu hz)).trans
    (mul_le_mul_of_nonneg_left ?_ hL)
  refine (dist_pi_le_iff dist_nonneg).mpr ?_
  rintro (_|r)
  · exact le_rfl
  · simpa only [Option.elim_some, dist_self] using (dist_nonneg : 0 ≤ dist v z)

private theorem lip_left {v : Axis F → ℝ} (hv : v ∈ P.Z x.i) (z : Axis F → ℝ) :
    ‖value x u v - value x u z‖ ≤ ((P.L:ℝ) + P.B*L) * dist v z := by
  let Z := fun y => x.Z (fun r => r.elim y u)
  let f := fun y => (P.ρ x.i y : ℂ)
  have hsplit : value x u v - value x u z = (f v-f z)*Z v + f z*(Z v-Z z) := by
    change f v * Z v - f z * Z z = _
    ring
  rw [hsplit,add_mul,mul_assoc P.B]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_mul]
    refine (mul_le_of_le_one_right (norm_nonneg _) (x.norm _ (supported x hu hv))).trans ?_
    unfold f
    rw [← Complex.ofReal_sub,Complex.norm_real,← dist_eq_norm]
    exact (P.lip x.i).dist_le_mul v z
  · by_cases hz : z ∈ P.Z x.i
    · rw [norm_mul]
      exact mul_le_mul (rho_bound P _ _) (test_lip x hu hL hv hz) (norm_nonneg _) P.hB
    · have hf : f z = 0 := by unfold f; rw [P.off _ _ hz,Complex.ofReal_zero]
      rw [hf,zero_mul,norm_zero]
      exact mul_nonneg P.hB (mul_nonneg hL dist_nonneg)

theorem lip (v z : Axis F → ℝ) :
    ‖value x u v - value x u z‖ ≤ ((P.L:ℝ) + P.B*L) * dist v z := by
  by_cases hv : v ∈ P.Z x.i
  · exact lip_left x hu hL hv z
  by_cases hz : z ∈ P.Z x.i
  · rw [norm_sub_rev,dist_comm]
    exact lip_left x hu hL hz v
  rw [off x u hv,off x u hz,sub_zero,norm_zero]
  exact mul_nonneg (add_nonneg (by positivity) (mul_nonneg P.hB hL)) dist_nonneg

theorem lipschitz :
    LipschitzWith (Real.toNNReal ((P.L:ℝ) + P.B*L)) (value x u) := by
  refine LipschitzWith.of_dist_le_mul fun v z => ?_
  rw [dist_eq_norm]
  exact (lip x hu hL v z).trans (mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal _) dist_nonneg)

theorem continuous : Continuous (value x u) := (lipschitz x hu hL).continuous

theorem integrable {φ : (Axis F → ℝ) → ℂ} (hφ : Continuous φ) :
    Integrable (fun v => value x u v * φ v) volume :=
  ((continuous x hu hL).mul hφ).integrable_of_hasCompactSupport
    ((compact x u).mul_right (f' := φ))

theorem integrable_test {φ : (Axis F → ℝ) → ℂ} (hφ : Continuous φ) :
    Integrable (fun v => x.Z (fun r => r.elim v u) * φ v) (P.μ x.i) := by
  have hl : LipschitzOnWith (Real.toNNReal L)
      (fun v => x.Z (fun r => r.elim v u)) (P.Z x.i) := by
    refine LipschitzOnWith.of_dist_le_mul fun _ hv _ hz => ?_
    rw [dist_eq_norm]
    exact (test_lip x hu hL hv hz).trans
      (mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal _) dist_nonneg)
  exact GridIntegral.integrable P _ (hl.continuousOn.mul hφ.continuousOn)

end WeightedDensity
#print axioms WeightedDensity.rho_integrable
#print axioms WeightedDensity.nonneg
#print axioms WeightedDensity.measure_eq
#print axioms WeightedDensity.integrate
#print axioms WeightedDensity.rho_bound
#print axioms WeightedDensity.off
#print axioms WeightedDensity.support
#print axioms WeightedDensity.compact
#print axioms WeightedDensity.integral
#print axioms WeightedDensity.norm
#print axioms WeightedDensity.lip
#print axioms WeightedDensity.lipschitz
#print axioms WeightedDensity.continuous
#print axioms WeightedDensity.integrable
#print axioms WeightedDensity.integrable_test
