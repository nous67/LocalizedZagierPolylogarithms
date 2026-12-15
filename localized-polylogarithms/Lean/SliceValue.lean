import HeadGeometry
import HeadTransform
import DensityValue
import TripleTail

/-!
# Physical value of three head slices

For fixed tail variables the three frequency changes are different.
The inverse Fourier integral solves for the third head coordinate.
Only the determinant of that multiplier remains. The physical formula
uses the multiplication operators in the integral basis, with no
choice of an equivalence or witnesses of invertibility in the value.
-/
noncomputable section
open NumberField MeasureTheory WeightFive.FourierCount
open NumberField.mixedEmbedding (mixedSpace normAtPlace)
open scoped Classical FourierTransform RealInnerProductSpace
namespace SliceValue
open HeadGeometry MainData GlobalSieve

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 220000

section General
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

/-- The first transform is bounded by its original L¹ norm. The other
two transforms have integrable squares even after the frequency changes. -/
theorem spectra (A B C : V ≃L[ℝ] V) (f g h : V → ℂ)
    (hf : Integrable f) (hg : Continuous g) (hsg : HasCompactSupport g)
    (hh : Continuous h) (hsh : HasCompactSupport h) :
    Integrable (fun w => 𝓕 f (A w) * 𝓕 g (B w) * 𝓕 h (C w)) := by
  have ig := HeadSpectrum.integrable_comp B (Autocorrelation.energy g hg hsg).1
  have ih := HeadSpectrum.integrable_comp C (Autocorrelation.energy h hh hsh).1
  have cf := (Autocorrelation.fourier_continuous hf).comp A.continuous
  have cg := (Autocorrelation.fourier_continuous (hg.integrable_of_hasCompactSupport hsg)).comp
    B.continuous
  have ch := (Autocorrelation.fourier_continuous (hh.integrable_of_hasCompactSupport hsh)).comp
    C.continuous
  refine ((ig.add ih).const_mul (∫ x, ‖f x‖)).mono' ((cf.mul cg).mul ch).aestronglyMeasurable ?_
  exact ae_of_all _ fun w => TripleTail.product
    (VectorFourier.norm_fourierIntegral_le_integral_norm Real.fourierChar volume (innerₗ V) f (A w))

end General

variable {F : Type} [Field F] [NumberField F]

/-- Physical-space convolution with the third variable eliminated. -/
def physical (a b c : mixedSpace F) (f g h : E F → ℂ) : ℂ :=
  |(action c).det|⁻¹ •
    (∫ x, ∫ y, f x * g y * h (action (reciprocal c) (-(action a x + action b y))))

private theorem transpose_apply {z : mixedSpace F} (A : E F ≃L[ℝ] E F)
    (hA : ∀ w, A w = frequency z w) (x : E F) :
    DensityValue.transpose A x = -(action z x) := by
  apply ext_inner_right ℝ
  intro w
  rw [DensityValue.inner_transpose,hA,frequency,ContinuousLinearMap.neg_apply,
    inner_neg_right,ContinuousLinearMap.adjoint_inner_right,inner_neg_left]

private theorem abs_det (z : mixedSpace F) (hz : ∀ ν, normAtPlace ν z ≠ 0) :
    |(DensityValue.transpose (automorphism z hz)).toContinuousLinearMap.det| =
      |(action z).det| := by
  have he : (DensityValue.transpose (automorphism z hz)).toContinuousLinearMap.toLinearMap =
      (-1 : ℝ) • (action z).toLinearMap := by
    apply LinearMap.ext
    intro x
    change DensityValue.transpose (automorphism z hz) x = (-1:ℝ) • action z x
    rw [neg_one_smul]
    exact transpose_apply _ (fun _ => rfl) _
  unfold ContinuousLinearMap.det
  rw [he,LinearMap.det_smul,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul]

/-- The three minus signs from the Fourier convention cancel in the
physical equation. -/
theorem inversion (a b c : mixedSpace F) (f g h : E F → ℂ)
    (ha : ∀ ν, normAtPlace ν a ≠ 0) (hb : ∀ ν, normAtPlace ν b ≠ 0)
    (hc : ∀ ν, normAtPlace ν c ≠ 0)
    (hf : Continuous f) (hsf : HasCompactSupport f)
    (hg : Continuous g) (hsg : HasCompactSupport g)
    (hh : Continuous h) (hsh : HasCompactSupport h) :
    (∫ w, 𝓕 f (frequency a w) * 𝓕 g (frequency b w) * 𝓕 h (frequency c w)) =
      physical a b c f g h := by
  let A := automorphism a ha
  let B := automorphism b hb
  let C := automorphism c hc
  have hi := spectra A B C f g h (hf.integrable_of_hasCompactSupport hsf) hg hsg hh hsh
  refine (DensityValue.distinct A B C f g h hf hsf hg hsg hh hsh hi).trans ?_
  have ht (x y : E F) :
      (DensityValue.transpose C).symm (-(DensityValue.transpose A x + DensityValue.transpose B y)) =
        action (reciprocal c) (-(action a x + action b y)) := by
    rw [← DensityValue.transpose_symm,
      transpose_apply (z := reciprocal c) C.symm (fun _ => rfl),
      transpose_apply (z := a) A (fun _ => rfl),
      transpose_apply (z := b) B (fun _ => rfl), ← neg_add, neg_neg, map_neg]
  simp only [physical, ht, C, abs_det]

variable {C : Type*} [Fintype C] {P : Family (Axis F) C}
  {k l m : ℕ} {T T' T'' : Finset C} {L : ℝ}

def multiplier (H : ℝ) (s : ℕ) (a : 𝓞 F) (u : Fin k → Axis F → ℝ) : mixedSpace F :=
  RealShift.coeff H s a * ∏ j, TileApprox.chart F (u j)

variable (H : ℝ) (s t r : ℕ) (a b c : 𝓞 F)
  (x : Test F P k T L) (y : Test F P l T' L) (z : Test F P m T'' L)
  (u : Fin k → Axis F → ℝ) (v : Fin l → Axis F → ℝ) (w : Fin m → Axis F → ℝ)

/-- The physical density at zero for a fixed triple of tails. -/
def value : ℂ :=
  physical (multiplier H s a u) (multiplier H t b v) (multiplier H r c w)
    (HeadTransform.density x u) (HeadTransform.density y v) (HeadTransform.density z w)

theorem frequency_eq (ha : ∀ ν, normAtPlace ν (multiplier H s a u) ≠ 0) (β : Axis F → ℝ) :
    HeadSplit.slice H s a x β u =
      𝓕 (HeadTransform.density x u) (frequency (multiplier H s a u) (WithLp.toLp 2 β)) :=
  HeadTransform.slice H s a x u (automorphism _ ha) (pairing _) β

variable (hL : 0 ≤ L) (hu : ∀ j, u j ∈ P.Z (x.j j)) (hv : ∀ j, v j ∈ P.Z (y.j j))
  (hw : ∀ j, w j ∈ P.Z (z.j j))
  (ha : ∀ ν, normAtPlace ν (multiplier H s a u) ≠ 0)
  (hb : ∀ ν, normAtPlace ν (multiplier H t b v) ≠ 0)
  (hc : ∀ ν, normAtPlace ν (multiplier H r c w) ≠ 0)

include hL hu hv hw ha hb hc

theorem integrable :
    Integrable (fun β => HeadSplit.slice H s a x β u * HeadSplit.slice H t b y β v *
      HeadSplit.slice H r c z β w) := by
  simp_rw [frequency_eq H s a x u ha,frequency_eq H t b y v hb,frequency_eq H r c z w hc]
  have hi := spectra (automorphism _ ha) (automorphism _ hb) (automorphism _ hc)
    _ _ _ (HeadTransform.integrable x hu hL)
    (HeadTransform.continuous y hv hL) (HeadTransform.compact y v)
    (HeadTransform.continuous z hw hL) (HeadTransform.compact z w)
  exact (PiLp.volume_preserving_toLp (Axis F)).integrable_comp_of_integrable hi

/-- Absolute convergence and the change of variables need only
nonvanishing of the three actual multipliers at each infinite place. -/
theorem identity :
    (∫ β, HeadSplit.slice H s a x β u * HeadSplit.slice H t b y β v *
      HeadSplit.slice H r c z β w) = value H s t r a b c x y z u v w := by
  simp_rw [frequency_eq H s a x u ha,frequency_eq H t b y v hb,frequency_eq H r c z w hc]
  refine ((EuclideanSpace.volume_preserving_measurableEquiv (Axis F)).symm.integral_comp'
    (fun ξ => 𝓕 (HeadTransform.density x u) (frequency (multiplier H s a u) ξ) *
      𝓕 (HeadTransform.density y v) (frequency (multiplier H t b v) ξ) *
      𝓕 (HeadTransform.density z w) (frequency (multiplier H r c w) ξ))).trans ?_
  exact inversion _ _ _ _ _ _ ha hb hc
    (HeadTransform.continuous x hu hL) (HeadTransform.compact x u)
    (HeadTransform.continuous y hv hL) (HeadTransform.compact y v)
    (HeadTransform.continuous z hw hL) (HeadTransform.compact z w)

end SliceValue
#print axioms SliceValue.spectra
#print axioms SliceValue.inversion
#print axioms SliceValue.frequency_eq
#print axioms SliceValue.integrable
#print axioms SliceValue.identity
