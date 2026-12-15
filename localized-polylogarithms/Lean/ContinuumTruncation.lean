import ContinuumEquation

/-!
# From bounded cylinder tests to square-integrable components

The marginal identity only needs bounded tests on a union of two
supports. On the diagonal, Fatou bounds the square of the restricted
factor. This supplies the domination for signed off-diagonal products.
No absolute continuity of the full equation measure is used.
-/
noncomputable section
open MeasureTheory Finset Filter MarginalControl
open Function (update)
open scoped Classical Topology ENNReal
namespace Continuum
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 200000

variable {I Ω : Type} [MeasurableSpace Ω]
    {k : ℕ} {X : Fin k → Type} [∀ i, MeasurableSpace (X i)]

/-- The test may depend on every coordinate of the union. The functions
are allowed to be measurable in the completion of the box measure. -/
def CylinderTests (μ : ∀ i, Measure (X i)) (live : I → Prop) (dep : Fin k → I → Prop)
    (K : (∀ j, X j) → I → I → ℝ) (ν : Measure Ω) (p : Ω → ∀ j, X j) (f : Ω → I → ℝ) : Prop :=
  ∀ a b, live a → live b → ∀ φ : (∀ j, X j) → ℝ,
    AEStronglyMeasurable φ (Measure.pi μ) → (∃ R : ℝ, ∀ z, |φ z| ≤ R) →
    (∀ j, ¬dep j a → ¬dep j b → ∀ z t, φ (update z j t) = φ z) →
      Integrable (fun w => f w a * f w b * φ (p w)) ν ∧
      (∫ w, f w a * f w b * φ (p w) ∂ν) = ∫ z, K z a b * φ z ∂Measure.pi μ

namespace CylinderTests

theorem fatou {ν : Measure Ω} (F : ℕ → Ω → ℝ) (g : Ω → ℝ)
    (hi : ∀ n, Integrable (F n) ν) (he : ∀ x, ∀ᶠ n in atTop, F n x = g x)
    {C : ℝ} (hb : ∀ n, (∫ x, ‖F n x‖ ∂ν) ≤ C) : Integrable g ν := by
  have hm := aestronglyMeasurable_of_tendsto_ae (μ := ν) atTop
    (fun n => (hi n).aestronglyMeasurable) (g := g)
    (Eventually.of_forall fun x => tendsto_const_nhds.congr' ((he x).mono fun _ hh => hh.symm))
  refine ⟨hm,(hasFiniteIntegral_def _ _).mpr ?_⟩
  have hlim := lintegral_liminf_le' (fun n => (hi n).aestronglyMeasurable.enorm)
  have hx (x : Ω) : (liminf (fun n => ‖F n x‖ₑ) atTop) = ‖g x‖ₑ :=
    (liminf_congr ((he x).mono fun _ h => congrArg (fun z : ℝ => ‖z‖ₑ) h)).trans (liminf_const _)
  simp only [hx] at hlim
  refine lt_of_le_of_lt (hlim.trans (liminf_le_of_frequently_le' (x := ENNReal.ofReal C) ?_))
    ENNReal.ofReal_lt_top
  apply Frequently.of_forall
  intro n
  rw [← ofReal_integral_norm_eq_lintegral_enorm (hi n)]
  exact ENNReal.ofReal_le_ofReal (hb n)

def cut (n : ℕ) (x : ℝ) : ℝ := if |x| ≤ n then x else 0

theorem cut_le (n : ℕ) (x : ℝ) : |cut n x| ≤ n := by
  unfold cut
  split
  · assumption
  · simp

theorem cut_abs (n : ℕ) (x : ℝ) : |cut n x| ≤ |x| := by
  unfold cut
  split <;> simp

theorem cut_eq (x : ℝ) : ∀ᶠ n in atTop, cut n x = x := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop |x|] with n hn
  exact if_pos hn

theorem cut_meas {ν : Measure Ω} {u : Ω → ℝ} (h : AEStronglyMeasurable u ν) (n : ℕ) :
    AEStronglyMeasurable (fun z => cut n (u z)) ν := by
  have hm : Measurable (cut n) := measurable_id.ite
    (measurableSet_le measurable_id.abs measurable_const) measurable_const
  exact (hm.comp_aemeasurable h.aemeasurable).aestronglyMeasurable

variable {μ : ∀ i, Measure (X i)} {live : I → Prop} {dep : Fin k → I → Prop}
    {ν : Measure Ω} {p : Ω → ∀ j, X j}
    {f : Ω → I → ℝ} {K : (∀ j, X j) → I → I → ℝ}

theorem products (h : CylinderTests μ live dep K ν p f)
    {a b : I} (ha : live a) (hb : live b) {u v : (∀ j, X j) → ℝ}
    (hu : MemLp u 2 (Measure.pi μ)) (hv : MemLp v 2 (Measure.pi μ))
    (su : ∀ j, ¬dep j a → ∀ z t, u (update z j t) = u z)
    (sv : ∀ j, ¬dep j b → ∀ z t, v (update z j t) = v z) (n : ℕ) :
    let F := fun w => (f w a * cut n (u (p w))) * (f w b * cut n (v (p w)))
    Integrable F ν ∧ (∫ w, F w ∂ν) = ∫ z, K z a b * (cut n (u z) * cut n (v z)) ∂Measure.pi μ := by
  have he := h a b ha hb (fun z => cut n (u z) * cut n (v z))
    ((cut_meas hu.aestronglyMeasurable n).mul (cut_meas hv.aestronglyMeasurable n))
    ⟨(n:ℝ)*n,fun z => by
      simp only [abs_mul]
      exact mul_le_mul (cut_le _ _) (cut_le _ _) (abs_nonneg _) (by positivity)⟩
    (fun j h₁ h₂ z t => by simp only [su j h₁,sv j h₂])
  simpa only [mul_mul_mul_comm (f _ a) (f _ b)] using he

variable [∀ i, TopologicalSpace (X i)] [∀ i, CompactSpace (X i)]
    [∀ i, SecondCountableTopology (X i)] [∀ i, OpensMeasurableSpace (X i)]
    (hc : ∀ a b, Continuous (fun z => K z a b))

theorem cut_product_le (x y c d : ℝ) (n : ℕ) :
    ‖(c * cut n x) * (d * cut n y)‖ ≤ ‖(c * x) * (d * y)‖ := by
  simp only [Real.norm_eq_abs,abs_mul]
  exact mul_le_mul (mul_le_mul_of_nonneg_left (cut_abs _ _) (abs_nonneg _))
    (mul_le_mul_of_nonneg_left (cut_abs _ _) (abs_nonneg _)) (by positivity) (by positivity)

include hc

theorem kernel (a b : I) {u v : (∀ j, X j) → ℝ}
    (hu : MemLp u 2 (Measure.pi μ)) (hv : MemLp v 2 (Measure.pi μ)) :
    Integrable (fun z => K z a b * (u z * v z)) (Measure.pi μ) := by
  obtain ⟨B,hB⟩ := isCompact_univ.exists_bound_of_continuousOn (hc a b).continuousOn
  exact (hu.integrable_mul hv).bdd_mul (hc a b).aestronglyMeasurable
    ⟨B,fun z => hB z (Set.mem_univ _)⟩

theorem kernel_approx (a b : I) {u v : (∀ j, X j) → ℝ}
    (hu : MemLp u 2 (Measure.pi μ)) (hv : MemLp v 2 (Measure.pi μ)) (n : ℕ) :
    let G := fun z => K z a b * (cut n (u z) * cut n (v z))
    Integrable G (Measure.pi μ) ∧ ∀ z, ‖G z‖ ≤ ‖K z a b * (u z * v z)‖ := by
  have h (z) : ‖K z a b * (cut n (u z) * cut n (v z))‖ ≤ ‖K z a b * (u z * v z)‖ := by
    simpa only [one_mul,mul_assoc] using cut_product_le (u z) (v z) (K z a b) 1 n
  exact ⟨(kernel hc a b hu hv).mono ((hc a b).aestronglyMeasurable.mul
    ((cut_meas hu.aestronglyMeasurable n).mul (cut_meas hv.aestronglyMeasurable n)))
    (Eventually.of_forall h),h⟩

theorem diagonal (h : CylinderTests μ live dep K ν p f) {a : I} (ha : live a)
    {u : (∀ j, X j) → ℝ} (hu : MemLp u 2 (Measure.pi μ))
    (su : ∀ j, ¬dep j a → ∀ z t, u (update z j t) = u z) :
    Integrable (fun w => (f w a * u (p w))^2) ν := by
  have ht := fun n => h.products ha ha hu hu su su n
  simp only [sq]
  refine fatou _ _ (fun n => (ht n).1) ?_
    (C := ∫ z, ‖K z a a * (u z * u z)‖ ∂Measure.pi μ) ?_
  · intro w
    filter_upwards [cut_eq (u (p w))] with n hn
    simp only [hn]
  · intro n
    simp only [Real.norm_of_nonneg (mul_self_nonneg _)]
    rw [(ht n).2]
    have hq := kernel_approx hc a a hu hu n
    exact integral_mono hq.1 (kernel hc a a hu hu).norm
      (fun z => (le_abs_self _).trans (hq.2 z))

theorem equation (h : CylinderTests μ live dep K ν p f) :
    Equation μ live dep K ν p f := by
  intro a b ha hb u v hu hv su sv
  let F := fun n w => (f w a * cut n (u (p w))) * (f w b * cut n (v (p w)))
  let L := fun w => (f w a * u (p w)) * (f w b * v (p w))
  let G := fun n z => K z a b * (cut n (u z) * cut n (v z))
  let R := fun z => K z a b * (u z * v z)
  let B := fun w => (f w a * u (p w))^2 + (f w b * v (p w))^2
  have hB : Integrable B ν := (h.diagonal hc ha hu su).add (h.diagonal hc hb hv sv)
  have hL (w) : ‖L w‖ ≤ B w := by
    unfold B L
    rw [Real.norm_eq_abs,abs_le]
    constructor <;> nlinarith [sq_nonneg (f w a * u (p w) + f w b * v (p w)),
      sq_nonneg (f w a * u (p w) - f w b * v (p w))]
  have hm (n) : AEStronglyMeasurable (F n) ν :=
    (h.products ha hb hu hv su sv n).1.aestronglyMeasurable
  have ht : ∀ᵐ w ∂ν, Tendsto (fun n => F n w) atTop (𝓝 (L w)) := by
    refine Eventually.of_forall fun w => tendsto_const_nhds.congr' ?_
    filter_upwards [cut_eq (u (p w)),cut_eq (v (p w))] with n h₁ h₂
    simp only [F,L,h₁,h₂]
  have hl : Integrable L ν := hB.mono' (aestronglyMeasurable_of_tendsto_ae _ hm ht)
    (Eventually.of_forall hL)
  have hr : Integrable R (Measure.pi μ) := kernel hc a b hu hv
  refine ⟨hl,hr,?_⟩
  have hl' := tendsto_integral_of_dominated_convergence B hm hB
    (fun n => Eventually.of_forall fun w => (cut_product_le _ _ _ _ _).trans (hL w)) ht
  have hr' : Tendsto (fun n => ∫ z, G n z ∂Measure.pi μ) atTop
      (𝓝 (∫ z, R z ∂Measure.pi μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun z => ‖R z‖)
      (fun n => (kernel_approx hc a b hu hv n).1.aestronglyMeasurable) hr.norm
      (fun n => Eventually.of_forall (kernel_approx hc a b hu hv n).2) ?_
    refine Eventually.of_forall fun z => tendsto_const_nhds.congr' ?_
    filter_upwards [cut_eq (u z),cut_eq (v z)] with n h₁ h₂
    simp only [G,R,h₁,h₂]
  exact tendsto_nhds_unique (hl'.congr' (Eventually.of_forall fun n =>
    (h.products ha hb hu hv su sv n).2)) hr'

end CylinderTests
end Continuum
#print axioms Continuum.CylinderTests.fatou
#print axioms Continuum.CylinderTests.diagonal
#print axioms Continuum.CylinderTests.equation
