import PairedPhysicalLimit
import PairedVolume

/-!
# The archimedean density and its arithmetic multiplier

The signed equation is evaluated in the mixed embedding. The shrinking
neighbourhoods are images of Euclidean balls under the integral basis.
Their denominator is ordinary volume in the mixed space. The real
density contains no Euler factors or arithmetic normalization.
-/
noncomputable section
open NumberField Finset Filter MeasureTheory WeightFive.FourierCount Metric Real
open scoped Classical Topology
namespace PairedDensity
open GlobalSieve MainData TileScales PairCondition PairedCount HeadGeometry
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 340000
set_option synthInstance.maxSize 780
set_option maxRecDepth 3800
variable {F : Type} [Field F] [NumberField F] {C : Type*} {ι : Type}
    (P : Family (Axis F) C) (p : Frame ι C) [DecidableEq ι] [Fintype ι]
    {A B D T : Finset ι} {N R n : ℕ}

open SingularProduct IsDedekindDomain

def kappa (d : Coeff F) : ℝ := ChartVolume.c F * (series d).re

theorem kappa_pos (d : Coeff F) : 0 < kappa d :=
  mul_pos (ChartVolume.pos F) (Complex.zero_lt_real.mp (MainMass.series_pos d))

theorem kappa_formula (d : Coeff F) :
    kappa d = (2⁻¹ : ℝ) ^ InfinitePlace.nrComplexPlaces F * Real.sqrt |(discr F : ℝ)| *
    ∏' i : HeightOneSpectrum (𝓞 F), (1 + if d.a * d.b * d.c ∈ i.asIdeal
      then ((Ideal.absNorm i.asIdeal : ℝ) - 1)⁻¹
      else -(((Ideal.absNorm i.asIdeal : ℝ) - 1)^2)⁻¹) := by
  unfold kappa ChartVolume.c series
  rw [Complex.ofReal_re]
  congr 1
  refine tprod_congr fun i => ?_
  simp only [correction,LocalEuler.mem_exceptional,primeNorm]

def window (F : Type) [Field F] [NumberField F] (r : ℝ) :=
  coordinates F '' ball (0:E F) r

def equation (d : Coeff F) (A B D : Finset ι) (z : ι → FreePairs.Vec F) :=
  RealShift.embed d.a * ∏ i ∈ A, TileApprox.chart F (z i) +
  RealShift.embed d.b * ∏ i ∈ B, TileApprox.chart F (z i) +
  RealShift.embed d.c * ∏ i ∈ D, TileApprox.chart F (z i)

omit [DecidableEq ι] [Fintype ι] in
theorem mem_window (d : Coeff F) (A B D : Finset ι) (z : ι → FreePairs.Vec F) (r : ℝ) :
    equation d A B D z ∈ window F r ↔ total d A B D z ∈ ball 0 r := by
  change equation d A B D z ∈ coordinates F '' ball (0:E F) r ↔
    (coordinates F).symm (equation d A B D z) ∈ ball 0 r
  constructor
  · rintro ⟨x,hx,he⟩
    rwa [← he,ContinuousLinearEquiv.symm_apply_apply]
  · intro hx
    exact ⟨_,hx,ContinuousLinearEquiv.apply_symm_apply _ _⟩

def smallBall (d : Coeff F) (A B D T : Finset ι) (z : ι → FreePairs.Vec F)
    (ψ : (ι → FreePairs.Vec F) → ℝ) (r : ℝ) : ℝ :=
  (∫ x, if equation d A B D (glue z x.1 x.2.1 x.2.2) ∈ window F r
    then ψ (glue z x.1 x.2.1 x.2.2) else 0 ∂freeLaw P p A B D T) / volume.real (window F r)

def density (d : Coeff F) (A B D T : Finset ι) (z : ι → FreePairs.Vec F)
    (ψ : (ι → FreePairs.Vec F) → ℝ) : ℝ :=
  limUnder (𝓝[>] (0:ℝ)) (smallBall P p d A B D T z ψ)

omit [Fintype ι] in
theorem normalize (d : Coeff F) (A B D T : Finset ι)
    (z : ι → FreePairs.Vec F) (ψ : (ι → FreePairs.Vec F) → ℝ) (r : ℝ) :
    average P p d A B D T z ψ r = kappa d * smallBall P p d A B D T z ψ r := by
  let f := fun x : FreePairs.Output F ↥(A \ T) ↥(B \ T) ↥(D \ T) =>
    if equation d A B D (glue z x.1 x.2.1 x.2.2) ∈ window F r
      then ψ (glue z x.1 x.2.1 x.2.2) else 0
  have he (x : FreePairs.Output F ↥(A \ T) ↥(B \ T) ↥(D \ T)) :
      (if total d A B D (glue z x.1 x.2.1 x.2.2) ∈ ball 0 r
       then series d * (ψ (glue z x.1 x.2.1 x.2.2) : ℂ) else 0) = series d * (f x : ℂ) := by
    unfold f
    simp only [mem_window]
    split <;> simp
  have hw : volume.real (window F r) = ChartVolume.c F * volume.real (ball (0:E F) r) := by
    rw [ChartVolume.covolume]
    exact PairedVolume.ball F r
  unfold average
  simp only [he,integral_const_mul,integral_complex_ofReal,
    Complex.smul_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero,smul_eq_mul]
  change _ = kappa d * ((∫ x, f x ∂freeLaw P p A B D T) / volume.real (window F r))
  rw [hw,kappa,div_eq_mul_inv,mul_inv]
  have hc := (ChartVolume.pos F).ne'
  field_simp

theorem physical_limit (d : Coeff F) (g : Groups A B D R) (small : T.card < R)
    (H : ℝ) (v : ι → 𝓞 F) (ψ : (ι → FreePairs.Vec F) → ℝ)
    (ht : Tendsto (average P p d A B D T (JointPaired.scale H v) ψ) (𝓝[>] (0:ℝ))
      (𝓝 (reference P p H d g small v ψ))) :
    Tendsto (smallBall P p d A B D T (JointPaired.scale H v) ψ) (𝓝[>] (0:ℝ))
      (𝓝 (density P p d A B D T (JointPaired.scale H v) ψ)) ∧
    reference P p H d g small v ψ =
      kappa d * density P p d A B D T (JointPaired.scale H v) ψ := by
  have hk := (kappa_pos d).ne'
  have he : (fun r => average P p d A B D T (JointPaired.scale H v) ψ r / kappa d) =
      smallBall P p d A B D T (JointPaired.scale H v) ψ := by
    funext r
    rw [normalize,mul_div_cancel_left₀ _ hk]
  have hl := ht.div_const (kappa d)
  rw [he] at hl
  unfold density
  rw [hl.limUnder_eq]
  exact ⟨hl,(mul_div_cancel₀ _ hk).symm⟩

end PairedDensity
#print axioms PairedDensity.kappa_pos
#print axioms PairedDensity.kappa_formula
#print axioms PairedDensity.mem_window
#print axioms PairedDensity.normalize
#print axioms PairedDensity.physical_limit
