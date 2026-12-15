import ZagierAnalytic
import ZagierGlobalValues

/-!
# Integral trilogarithm periods over a totally real field

The even-weight period space vanishes. Thus the lower rationality condition
in weight three is automatic. The resulting localized integral cycles have
both their recursive boundary and their exterior-square tensor boundary zero.
-/
noncomputable section
open NumberField Module PeriodCriterion ZagierIntegral
open scoped Classical TensorProduct
namespace ZagierComparison
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 360000
set_option maxRecDepth 4600

variable (F : Type) [Field F] [NumberField F] [IsTotallyReal F]

theorem totally_real_places (m : ℕ) (he : Even m) : IsEmpty (Place F m) :=
  ⟨fun p => (InfinitePlace.not_isReal_iff_isComplex.mpr (p.property he))
    (IsTotallyReal.isReal p.val)⟩

theorem totally_real_rational (v : Values F) (i : ℕ) (he : Even (i+2)) :
    RationalPeriods F v i := by
  letI := totally_real_places F (i+2) he
  exact ⟨basis F i, fun _ _ j => isEmptyElim j⟩

theorem totally_real_even (i : ℕ) (he : Even (i+2)) (η : ℝ) :
    ∃ w : Place F (i+2) → FormalZ F,
      (∀ j, sumBoundary F (globalValues F) i (w j) = 0) ∧
      (∀ j x, x ∈ (w j).support → region F η x.val) ∧
      (basis F i).det (fun j => classicalColumn F i (w j)) = 1 := by
  letI := totally_real_places F (i+2) he
  refine ⟨fun _ => 0, fun j => isEmptyElim j, fun j => isEmptyElim j, ?_⟩
  rw [(basis F i).det_isEmpty]
  rfl

theorem totally_real_weight_three {η : ℝ} (hη : 0 < η) :
    ∃ w : Place F 3 → FormalZ F,
      (∀ j, sumBoundary F (globalValues F) 1 (w j) = 0) ∧
      (∀ j x, x ∈ (w j).support → region F η x.val) ∧
      (basis F 1).det (fun j => classicalColumn F 1 (w j)) ≠ 0 := by
  apply integral_period_rank F 1 hη (globalValues F) (global_agrees F 1 η)
  intro j hj
  have h0 : j = 0 := by omega
  subst j
  exact totally_real_rational F _ _ (by norm_num)

omit [NumberField F] [IsTotallyReal F] in
theorem trilogarithm_boundary (v : Values F) (z : FormalZ F)
    (hz : sumBoundary F v 1 z = 0) :
    (∑ a ∈ z.support, z a • (bot F a.val ⊗ₜ[ℤ] logZ F a.val)) = 0 := by
  let φ := TensorProduct.map (δ F v 0).toIntLinearMap
    (LinearMap.id : Additive Fˣ →ₗ[ℤ] Additive Fˣ)
  have hraw (a : Args F) :
      φ (raw F v 1 a.val) = bot F a.val ⊗ₜ[ℤ] logZ F a.val := by
    change TensorProduct.map (δ F v 0).toIntLinearMap
      (LinearMap.id : Additive Fˣ →ₗ[ℤ] Additive Fˣ)
      (s F v 0 a.val ⊗ₜ[ℤ] logZ F a.val) = _
    rw [TensorProduct.map_tmul]
    change (δ F v 0 (s F v 0 a.val) ⊗ₜ[ℤ] logZ F a.val) = _
    rw [δ_two F v a.val a.property]
  have h := congrArg φ hz
  simpa only [sumBoundary, LinearMap.toAddMonoidHom_coe, Finsupp.linearCombination_apply,
    Finsupp.sum, map_sum, map_zsmul, hraw, map_zero] using h

theorem totally_real_trilogarithm {η : ℝ} (hη : 0 < η) :
    ∃ w : Place F 3 → FormalZ F,
      (∀ j, (∑ x ∈ (w j).support, w j x • (bot F x.val ⊗ₜ[ℤ] logZ F x.val)) = 0) ∧
      (∀ j x, x ∈ (w j).support → region F η x.val) ∧
      (basis F 1).det (fun j => classicalColumn F 1 (w j)) ≠ 0 := by
  obtain ⟨w, hw, hn, hd⟩ := totally_real_weight_three F hη
  exact ⟨w, fun j => trilogarithm_boundary F _ _ (hw j), hn, hd⟩

end ZagierComparison

#print axioms ZagierComparison.totally_real_rational
#print axioms ZagierComparison.totally_real_even
#print axioms ZagierComparison.totally_real_weight_three
#print axioms ZagierComparison.trilogarithm_boundary
#print axioms ZagierComparison.totally_real_trilogarithm
