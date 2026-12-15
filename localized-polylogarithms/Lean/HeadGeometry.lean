import RealShift

/-!
# Head-variable Fourier coordinates for a compact family of multipliers

Transfer multiplication to the Euclidean coordinates of the integral
basis, then use the negative adjoint for the frequency variable. The
inverse is the same construction applied to the componentwise reciprocal.
Continuity on the compact parameter set controls both the inverse operator
norm and the reciprocal absolute determinant.
-/
noncomputable section
open NumberField WeightFive.FourierCount
open NumberField.mixedEmbedding (mixedSpace normAtPlace)
open scoped InnerProductSpace
namespace HeadGeometry
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 180000

abbrev E (F : Type) [Field F] [NumberField F] := EuclideanSpace ℝ (Axis F)

variable {F : Type} [Field F] [NumberField F]

def coordinates (F : Type) [Field F] [NumberField F] : E F ≃L[ℝ] mixedSpace F :=
  (EuclideanSpace.equiv (Axis F) ℝ).trans (TileApprox.chart F)

def multiplication (F : Type) [Field F] [NumberField F] :
    mixedSpace F →L[ℝ] mixedSpace F →L[ℝ] mixedSpace F :=
  LinearMap.toContinuousLinearMap
    (LinearMap.toContinuousLinearMap.toLinearMap.comp (LinearMap.mul ℝ (mixedSpace F)))

def action (z : mixedSpace F) : E F →L[ℝ] E F :=
  (coordinates F).symm.toContinuousLinearMap.comp
    (((multiplication F) z).comp (coordinates F).toContinuousLinearMap)

theorem action_apply (z : mixedSpace F) (v : E F) :
    action z v = (coordinates F).symm (z * coordinates F v) := rfl

theorem continuous_action (F : Type) [Field F] [NumberField F] :
    Continuous (action (F := F)) := by
  let A : mixedSpace F →ₗ[ℝ] (E F →L[ℝ] E F) :=
    { toFun := action
      map_add' := by
        intro z w
        apply ContinuousLinearMap.ext
        intro v
        rw [ContinuousLinearMap.add_apply,action_apply,action_apply,action_apply,add_mul,map_add]
      map_smul' := by
        intro r z
        apply ContinuousLinearMap.ext
        intro v
        rw [RingHom.id_apply,ContinuousLinearMap.smul_apply,action_apply,action_apply,
          smul_mul_assoc,map_smul] }
  exact A.continuous_of_finiteDimensional

def frequency (z : mixedSpace F) : E F →L[ℝ] E F := -(action z).adjoint

theorem continuous_frequency (F : Type) [Field F] [NumberField F] :
    Continuous (frequency (F := F)) :=
  (ContinuousLinearMap.adjoint.continuous.comp (continuous_action F)).neg

theorem pairing (z : mixedSpace F) (β v : Axis F → ℝ) :
    -⟪WithLp.toLp 2 v, frequency z (WithLp.toLp 2 β)⟫_ℝ =
      RealShift.dual F β (z * TileApprox.chart F v) := by
  rw [frequency,ContinuousLinearMap.neg_apply,inner_neg_right,neg_neg,
    ContinuousLinearMap.adjoint_inner_right,action_apply]
  change ⟪WithLp.toLp 2 ((TileApprox.chart F).symm (z * TileApprox.chart F v)),
    WithLp.toLp 2 β⟫_ℝ = _
  simp only [EuclideanSpace.inner_toLp_toLp,star_trivial,dotProduct,RealShift.dual,
    ContinuousLinearMap.sum_apply,ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.smul_apply,ContinuousLinearMap.comp_apply,ContinuousLinearEquiv.coe_coe,
    ContinuousLinearMap.proj_apply,smul_eq_mul]

private theorem cancel {z w : mixedSpace F} (h : w*z = 1) (x : E F) :
    frequency z (frequency w x) = x := by
  have hm : (action w).comp (action z) = ContinuousLinearMap.id ℝ (E F) := by
    apply ContinuousLinearMap.ext
    intro y
    rw [ContinuousLinearMap.comp_apply,action_apply,action_apply,
      ContinuousLinearEquiv.apply_symm_apply,← mul_assoc,h,one_mul,
      ContinuousLinearEquiv.symm_apply_apply,ContinuousLinearMap.id_apply]
  have he := congrArg (fun T : E F →L[ℝ] E F => T.adjoint) hm
  simp only [ContinuousLinearMap.adjoint_comp,ContinuousLinearMap.adjoint_id] at he
  simp only [frequency,ContinuousLinearMap.neg_apply,map_neg,neg_neg]
  exact DFunLike.congr_fun he x

def reciprocal (z : mixedSpace F) : mixedSpace F :=
  (fun i => (z.1 i)⁻¹,fun i => (z.2 i)⁻¹)

omit [NumberField F] in
private theorem first {z : mixedSpace F} (h : ∀ v, normAtPlace v z ≠ 0)
    (i : {v : InfinitePlace F // v.IsReal}) : z.1 i ≠ 0 := by
  have h' := h i.val
  rw [mixedEmbedding.normAtPlace_apply_of_isReal i.property] at h'
  exact norm_ne_zero_iff.mp h'

omit [NumberField F] in
private theorem second {z : mixedSpace F} (h : ∀ v, normAtPlace v z ≠ 0)
    (i : {v : InfinitePlace F // v.IsComplex}) : z.2 i ≠ 0 := by
  have h' := h i.val
  rw [mixedEmbedding.normAtPlace_apply_of_isComplex i.property] at h'
  exact norm_ne_zero_iff.mp h'

omit [NumberField F] in
theorem reciprocal_mul {z : mixedSpace F} (h : ∀ v, normAtPlace v z ≠ 0) :
    reciprocal z * z = 1 :=
  Prod.ext (funext fun i => inv_mul_cancel₀ (first h i))
    (funext fun i => inv_mul_cancel₀ (second h i))

omit [NumberField F] in
theorem continuousOn_reciprocal {Z : Set (mixedSpace F)}
    (hn : ∀ z ∈ Z, ∀ v, normAtPlace v z ≠ 0) : ContinuousOn reciprocal Z := by
  apply ContinuousOn.prodMk
  · exact continuousOn_pi.mpr fun i =>
      ((continuous_apply i).comp continuous_fst).continuousOn.inv₀ (fun z hz => first (hn z hz) i)
  · exact continuousOn_pi.mpr fun i =>
      ((continuous_apply i).comp continuous_snd).continuousOn.inv₀ (fun z hz => second (hn z hz) i)

def automorphism (z : mixedSpace F) (h : ∀ v, normAtPlace v z ≠ 0) : E F ≃L[ℝ] E F where
  toFun := frequency z
  invFun := frequency (reciprocal z)
  map_add' := map_add _
  map_smul' := map_smul _
  left_inv := cancel ((mul_comm _ _).trans (reciprocal_mul h))
  right_inv := cancel (reciprocal_mul h)
  continuous_toFun := (frequency z).continuous
  continuous_invFun := (frequency (reciprocal z)).continuous

theorem uniform (F : Type) [Field F] [NumberField F] {Z : Set (mixedSpace F)}
    (hZ : IsCompact Z) (hn : ∀ z ∈ Z, ∀ v, normAtPlace v z ≠ 0) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ z ∈ Z, ∃ B : E F ≃L[ℝ] E F,
      (∀ β v : Axis F → ℝ, -⟪WithLp.toLp 2 v, B (WithLp.toLp 2 β)⟫_ℝ =
        RealShift.dual F β (z * TileApprox.chart F v)) ∧
      ‖B.symm.toContinuousLinearMap‖ ≤ K ∧ |B.toContinuousLinearMap.det|⁻¹ ≤ K := by
  have hi := (continuous_frequency F).comp_continuousOn (continuousOn_reciprocal hn)
  obtain ⟨A,hA⟩ := hZ.exists_bound_of_continuousOn hi
  obtain ⟨D,hD⟩ := hZ.exists_bound_of_continuousOn
    (ContinuousLinearMap.continuous_det.comp_continuousOn hi)
  refine ⟨max 1 (max A D),le_max_left _ _,?_⟩
  intro z hz
  let B := automorphism z (hn z hz)
  refine ⟨B,pairing z,(hA z hz).trans ((le_max_left _ _).trans (le_max_right _ _)),?_⟩
  rw [← abs_inv,← ContinuousLinearEquiv.det_coe_symm,← Real.norm_eq_abs]
  exact (hD z hz).trans ((le_max_right _ _).trans (le_max_right _ _))

end HeadGeometry
#print axioms HeadGeometry.action_apply
#print axioms HeadGeometry.continuous_action
#print axioms HeadGeometry.continuous_frequency
#print axioms HeadGeometry.pairing
#print axioms HeadGeometry.reciprocal_mul
#print axioms HeadGeometry.continuousOn_reciprocal
#print axioms HeadGeometry.automorphism
#print axioms HeadGeometry.uniform
