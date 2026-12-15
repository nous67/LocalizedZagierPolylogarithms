import Mathlib

/-!
# A measure on the equation from thin neighborhoods

For a continuous nonnegative residual on a compact box, suppose that
the scaled integrals over shrinking sublevel sets converge against each
continuous real test. The limiting functional is a finite positive
measure supported on the zero set. The scale need not be bounded.
-/
noncomputable section
open MeasureTheory Filter CompactlySupported CompactlySupportedContinuousMap
open scoped Topology
namespace FiniteANOVA
set_option maxHeartbeats 1700000

variable {X : Type*} [TopologicalSpace X] [T2Space X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] (D : X → ℝ) (a : ℝ → ℝ)

def thin (f : X → ℝ) (r : ℝ) :=
  a r * ∫ z in {z | D z < r}, f z ∂μ

theorem thin_measure (hD : Continuous D) (hn : ∀ z, 0 ≤ D z)
    (ha : ∀ r, 0 < r → 0 ≤ a r)
    (lim : ∀ f : X → ℝ, Continuous f → ∃ b, Tendsto (thin μ D a f) (𝓝[>] 0) (𝓝 b)) :
    ∃ ν : Measure X, IsFiniteMeasure ν ∧ (∀ᵐ z ∂ν, D z = 0) ∧
      ∀ f : X → ℝ, Continuous f →
        Tendsto (thin μ D a f) (𝓝[>] 0) (𝓝 (∫ z, f z ∂ν)) := by
  choose L hL using fun f : C_c(X,ℝ) => lim f f.continuous
  have hi (f : C_c(X,ℝ)) : Integrable f μ :=
    f.continuous.integrable_of_hasCompactSupport f.hasCompactSupport
  let Λ : C_c(X,ℝ) →ₚ[ℝ] ℝ := {
    toFun := L
    map_add' := by
      intro f g
      refine tendsto_nhds_unique (hL (f+g)) (((hL f).add (hL g)).congr' ?_)
      refine Eventually.of_forall fun r => ?_
      change a r * (∫ z in {z | D z < r}, f z ∂μ) +
         a r * (∫ z in {z | D z < r}, g z ∂μ) =
         a r * ∫ z in {z | D z < r}, f z + g z ∂μ
      rw [integral_add (hi f).integrableOn (hi g).integrableOn,mul_add]
    map_smul' := by
      intro c f
      refine tendsto_nhds_unique (hL (c • f)) (((hL f).const_mul c).congr' ?_)
      refine Eventually.of_forall fun r => ?_
      change c * (a r * (∫ z in {z | D z < r}, f z ∂μ)) =
        a r * ∫ z in {z | D z < r}, c * f z ∂μ
      rw [integral_const_mul,mul_left_comm]
    monotone' := by
      intro f g h
      refine le_of_tendsto_of_tendsto (hL f) (hL g) ?_
      filter_upwards [self_mem_nhdsWithin] with r hr
      exact mul_le_mul_of_nonneg_left
        (integral_mono (hi f).integrableOn (hi g).integrableOn (fun z => h z)) (ha _ hr) }
  let ν := RealRMK.rieszMeasure Λ
  let one : C_c(X,ℝ) := ⟨⟨fun _ => 1,continuous_const⟩,HasCompactSupport.of_compactSpace _⟩
  haveI : IsFiniteMeasure ν := ⟨lt_of_le_of_lt (RealRMK.rieszMeasure_le_of_eq_one Λ
    (f := one) (fun _ => zero_le_one) isCompact_univ (fun _ _ => rfl)) ENNReal.ofReal_lt_top⟩
  have result (f : X → ℝ) (hf : Continuous f) :
      Tendsto (thin μ D a f) (𝓝[>] 0) (𝓝 (∫ z, f z ∂ν)) := by
    let g : C_c(X,ℝ) := ⟨⟨f,hf⟩,HasCompactSupport.of_compactSpace _⟩
    change Tendsto _ _ (𝓝 (∫ z, g z ∂(RealRMK.rieszMeasure Λ)))
    rw [RealRMK.integral_rieszMeasure]
    exact hL g
  refine ⟨ν,inferInstance,?_,result⟩
  have h₁ : Tendsto (fun r => r * thin μ D a (fun _ => 1) r) (𝓝[>] 0) (𝓝 0) := by
    simpa using (tendsto_id'.mpr (show 𝓝[>] (0:ℝ) ≤ 𝓝 0 from nhdsWithin_le_nhds)).mul
      (result (fun _ => 1) continuous_const)
  have h₀ : (∫ z, D z ∂ν) ≤ 0 := by
    refine le_of_tendsto_of_tendsto (result D hD) h₁ ?_
    filter_upwards [self_mem_nhdsWithin] with r hr
    simp only [thin]
    rw [mul_left_comm r,← integral_const_mul r]
    refine mul_le_mul_of_nonneg_left (integral_mono_ae
      (hD.integrable_of_hasCompactSupport (μ := μ) (HasCompactSupport.of_compactSpace _)).integrableOn
      (integrable_const (μ := μ.restrict {z | D z < r}) (r * 1)) ?_) (ha _ hr)
    filter_upwards [ae_restrict_mem (isOpen_lt hD continuous_const).measurableSet] with z hz
    exact (show D z < r from hz).le.trans_eq (mul_one r).symm
  exact (integral_eq_zero_iff_of_nonneg hn
    (hD.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))).mp
      (le_antisymm h₀ (integral_nonneg hn))

end FiniteANOVA

#print axioms FiniteANOVA.thin_measure
