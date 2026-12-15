import HeadSpectrum

/-!
# Recovering the density at zero

Fourier inversion at zero for a triple convolution identifies its
frequency integral with an iterated physical-space integral. The
integrability assumption is on the product of the three transforms.
-/

noncomputable section
open MeasureTheory
open scoped FourierTransform Convolution RealInnerProductSpace
namespace DensityValue

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

def triple (f g h : V → ℂ) : V → ℂ :=
  f ⋆[ContinuousLinearMap.mul ℂ ℂ] (g ⋆[ContinuousLinearMap.mul ℂ ℂ] h)

theorem iterated (f g h : V → ℂ) (v : V) :
    triple f g h v = ∫ x, ∫ y, f x * g y * h (v - x - y) := by
  simp only [triple,convolution_mul,← integral_const_mul,mul_assoc]

theorem iterated_zero (f g h : V → ℂ) :
    triple f g h 0 = ∫ x, ∫ y, f x * g y * h (-(x+y)) := by
  simp only [iterated,zero_add,sub_eq_add_neg,neg_add]

theorem transform {f g h : V → ℂ} (hf : Integrable f) (hg : Integrable g)
    (hh : Integrable h) :
    𝓕 (triple f g h) = fun w => 𝓕 f w * 𝓕 g w * 𝓕 h w := by
  funext w
  have hi := hg.integrable_convolution (ContinuousLinearMap.mul ℂ ℂ) hh
  rw [triple,Autocorrelation.fourier_convolution hf hi,
      Autocorrelation.fourier_convolution hg hh,mul_assoc]

/-- The second and third functions need only be integrable. -/
theorem of_integrable (f g h : V → ℂ) (hf : Continuous f) (hsf : HasCompactSupport f)
    (hg : Integrable g) (hh : Integrable h)
    (hi : Integrable (fun w => 𝓕 f w * 𝓕 g w * 𝓕 h w)) :
    (∫ w, 𝓕 f w * 𝓕 g w * 𝓕 h w) = triple f g h 0 := by
  have hif := hf.integrable_of_hasCompactSupport (μ := volume) hsf
  have hgh := hg.integrable_convolution (ContinuousLinearMap.mul ℂ ℂ) hh
  have ht : Integrable (triple f g h) := hif.integrable_convolution _ hgh
  have hc : Continuous (triple f g h) :=
    hsf.continuous_convolution_left _ hf hgh.locallyIntegrable
  rw [← transform hif hg hh] at hi
  have he := ht.fourier_inversion hi (hc.continuousAt (x := 0))
  rw [Real.fourierIntegralInv_eq,transform hif hg hh] at he
  simpa using he

theorem at_zero (f g h : V → ℂ) (hf : Continuous f) (hsf : HasCompactSupport f)
    (hg : Continuous g) (hsg : HasCompactSupport g) (hh : Continuous h)
    (hsh : HasCompactSupport h) (hi : Integrable (fun w => 𝓕 f w * 𝓕 g w * 𝓕 h w)) :
    (∫ w, 𝓕 f w * 𝓕 g w * 𝓕 h w) = triple f g h 0 :=
  of_integrable f g h hf hsf (hg.integrable_of_hasCompactSupport hsg)
    (hh.integrable_of_hasCompactSupport hsh) hi

theorem paired (B : V ≃L[ℝ] V) (f g h : V → ℂ)
    (hf : Continuous f) (hsf : HasCompactSupport f) (hg : Continuous g)
    (hsg : HasCompactSupport g) (hh : Continuous h) (hsh : HasCompactSupport h)
    (hi : Integrable (fun w => 𝓕 f (B w) * 𝓕 g (B w) * 𝓕 h (B w))) :
    (∫ w, 𝓕 f (B w) * 𝓕 g (B w) * 𝓕 h (B w)) =
      |B.toContinuousLinearMap.det|⁻¹ • triple f g h 0 := by
  have hi' : Integrable (fun w => 𝓕 f w * 𝓕 g w * 𝓕 h w) := by
    simpa only [B.apply_symm_apply] using HeadSpectrum.integrable_comp B.symm hi
  rw [HeadSpectrum.integral_comp B (fun w => 𝓕 f w * 𝓕 g w * 𝓕 h w),
    at_zero f g h hf hsf hg hsg hh hsh hi']

/-- The adjoint, viewed as a continuous linear equivalence. -/
def transpose (A : V ≃L[ℝ] V) : V ≃L[ℝ] V :=
  let T : V ≃ₗ[ℝ] V :=
    { LinearMap.adjoint A.toLinearEquiv.toLinearMap with
      invFun := LinearMap.adjoint A.symm.toLinearEquiv.toLinearMap
      left_inv := by
        intro x
        apply ext_inner_right ℝ
        intro y
        change ⟪LinearMap.adjoint A.symm.toLinearEquiv.toLinearMap
          (LinearMap.adjoint A.toLinearEquiv.toLinearMap x),y⟫ = ⟪x,y⟫
        rw [LinearMap.adjoint_inner_left,LinearMap.adjoint_inner_left]
        change ⟪x,A (A.symm y)⟫ = ⟪x,y⟫
        rw [A.apply_symm_apply]
      right_inv := by
        intro x
        apply ext_inner_right ℝ
        intro y
        change ⟪LinearMap.adjoint A.toLinearEquiv.toLinearMap
          (LinearMap.adjoint A.symm.toLinearEquiv.toLinearMap x),y⟫ = ⟪x,y⟫
        rw [LinearMap.adjoint_inner_left,LinearMap.adjoint_inner_left]
        change ⟪x,A.symm (A y)⟫ = ⟪x,y⟫
        rw [A.symm_apply_apply] }
  T.toContinuousLinearEquiv

omit [MeasurableSpace V] [BorelSpace V] in
theorem inner_transpose (A : V ≃L[ℝ] V) (x w : V) :
    ⟪transpose A x,w⟫ = ⟪x,A w⟫ :=
  LinearMap.adjoint_inner_left A.toLinearEquiv.toLinearMap w x

omit [MeasurableSpace V] [BorelSpace V] in
theorem transpose_symm (A : V ≃L[ℝ] V) : transpose A.symm = (transpose A).symm := rfl

/-- Density of the image under the transpose of the frequency change. -/
def transport (A : V ≃L[ℝ] V) (f : V → ℂ) (x : V) : ℂ :=
  |(transpose A).toContinuousLinearMap.det|⁻¹ • f ((transpose A).symm x)

omit [MeasurableSpace V] [BorelSpace V] in
theorem continuous_transport (A : V ≃L[ℝ] V) {f : V → ℂ} (hf : Continuous f) :
    Continuous (transport A f) :=
  continuous_const.smul (hf.comp (transpose A).symm.continuous)

omit [MeasurableSpace V] [BorelSpace V] in
theorem support_transport (A : V ≃L[ℝ] V) {f : V → ℂ} (hs : HasCompactSupport f) :
    HasCompactSupport (transport A f) := by
  apply HasCompactSupport.of_support_subset_isCompact (hs.isCompact.image (transpose A).continuous)
  intro x hx
  refine ⟨(transpose A).symm x,subset_tsupport _ ?_,(transpose A).apply_symm_apply x⟩
  intro hn
  exact hx (by rw [transport,hn,smul_zero])

theorem integral_transport (A : V ≃L[ℝ] V) (f G : V → ℂ) :
    (∫ x, transport A f x * G x) = ∫ x, f x * G (transpose A x) := by
  simp only [transport,smul_mul_assoc,integral_smul]
  rw [← HeadSpectrum.integral_comp (transpose A) (fun x => f ((transpose A).symm x) * G x)]
  simp only [ContinuousLinearEquiv.symm_apply_apply]

theorem fourier_transport (A : V ≃L[ℝ] V) (f : V → ℂ) (w : V) :
    𝓕 (transport A f) w = 𝓕 f (A w) := by
  have he := integral_transport A f (fun x => (𝐞 (-⟪x,w⟫) : ℂ))
  simp only [inner_transpose] at he
  simpa only [Real.fourierIntegral_eq,Circle.smul_def,smul_eq_mul,mul_comm] using he

theorem pair_transport (A B : V ≃L[ℝ] V) (f g : V → ℂ) (G : V → V → ℂ) :
    (∫ x, ∫ y, transport A f x * transport B g y * G x y) =
      ∫ x, ∫ y, f x * g y * G (transpose A x) (transpose B y) := by
  simp only [mul_assoc,integral_const_mul]
  rw [integral_transport A f (fun x => ∫ y, transport B g y * G x y)]
  simp only [integral_transport]

/-- The three dual transformations may differ. Elimination of the
third variable contributes exactly one reciprocal determinant. -/
theorem distinct (A B C : V ≃L[ℝ] V) (f g h : V → ℂ)
    (hf : Continuous f) (hsf : HasCompactSupport f)
    (hg : Continuous g) (hsg : HasCompactSupport g)
    (hh : Continuous h) (hsh : HasCompactSupport h)
    (hi : Integrable (fun w => 𝓕 f (A w) * 𝓕 g (B w) * 𝓕 h (C w))) :
    (∫ w, 𝓕 f (A w) * 𝓕 g (B w) * 𝓕 h (C w)) =
    |(transpose C).toContinuousLinearMap.det|⁻¹ •
      (∫ x, ∫ y, f x * g y * h ((transpose C).symm (-(transpose A x + transpose B y)))) := by
  have hi' : Integrable (fun w => 𝓕 (transport A f) w * 𝓕 (transport B g) w *
      𝓕 (transport C h) w) := by simpa only [fourier_transport] using hi
  have he := at_zero _ _ _ (continuous_transport A hf) (support_transport A hsf)
    (continuous_transport B hg) (support_transport B hsg)
    (continuous_transport C hh) (support_transport C hsh) hi'
  simp only [fourier_transport] at he
  rw [he,iterated_zero,pair_transport A B f g (fun x y => transport C h (-(x+y)))]
  simp only [transport,mul_smul_comm,integral_smul]

omit [MeasurableSpace V] [BorelSpace V] in
theorem det_transpose (A : V ≃L[ℝ] V) :
    (transpose A).toContinuousLinearMap.det = A.toContinuousLinearMap.det := by
  let b := stdOrthonormalBasis ℝ V
  change LinearMap.det (LinearMap.adjoint A.toLinearEquiv.toLinearMap) =
    LinearMap.det A.toLinearEquiv.toLinearMap
  rw [← LinearMap.det_toMatrix b.toBasis,LinearMap.toMatrix_adjoint b b,
    Matrix.det_conjTranspose,star_trivial,LinearMap.det_toMatrix]

end DensityValue
#print axioms DensityValue.iterated
#print axioms DensityValue.iterated_zero
#print axioms DensityValue.transform
#print axioms DensityValue.of_integrable
#print axioms DensityValue.at_zero
#print axioms DensityValue.paired
#print axioms DensityValue.inner_transpose
#print axioms DensityValue.transpose_symm
#print axioms DensityValue.continuous_transport
#print axioms DensityValue.support_transport
#print axioms DensityValue.integral_transport
#print axioms DensityValue.fourier_transport
#print axioms DensityValue.pair_transport
#print axioms DensityValue.distinct
#print axioms DensityValue.det_transpose
