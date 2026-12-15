import PairedSupportDensity
import PairWeakFull

/-!
# A continuous density for the paired limit law

The conditional density, with the left element fixed, is the right
density evaluated at the inverse multiplication map and divided by the
absolute determinant. Average it over the left probability.
-/
noncomputable section
open NumberField Finset Filter MeasureTheory Real WeightFive.FourierCount
open scoped Classical Topology NNReal ENNReal
namespace PairedSupport
open GlobalSieve TileScales FreePairs PairCondition PairWeak
set_option maxHeartbeats 470000
set_option synthInstance.maxHeartbeats 230000

variable {F : Type} [Field F] [NumberField F] {C ι : Type*}
  (P : Family (Axis F) C) (p : Frame ι C)

variable (hu : ∀ j, ∀ x ∈ P.Z j, ∀ v, mixedEmbedding.normAtPlace v (TileApprox.chart F x) ≠ 0)
    (i : ι)

def action (x : Vec F) : Vec F →L[ℝ] Vec F :=
  (TileApprox.chart F).symm.toContinuousLinearMap.comp
    (((HeadGeometry.multiplication F) (TileApprox.chart F x)).comp
      (TileApprox.chart F).toContinuousLinearMap)

theorem continuous_action : Continuous (action (F := F)) := by
  let l : Vec F →ₗ[ℝ] (Vec F →L[ℝ] Vec F) :=
    { toFun := action
      map_add' := by
        intro x y
        apply ContinuousLinearMap.ext
        intro z
        change pair F (x+y) z = pair F x z + pair F y z
        simp only [pair,map_add,add_mul]
      map_smul' := by
        intro c x
        apply ContinuousLinearMap.ext
        intro z
        change pair F (c • x) z = c • pair F x z
        simp only [pair,map_smul,smul_mul_assoc] }
  exact l.continuous_of_finiteDimensional

theorem det_ne (x : Vec F) (hx : ∀ v, mixedEmbedding.normAtPlace v (TileApprox.chart F x) ≠ 0) :
    (action x).det ≠ 0 :=
  (LinearEquiv.isUnit_det' (mulEquiv x hx).toLinearEquiv).ne_zero

def inverse (x z : Vec F) := (TileApprox.chart F).symm
  (HeadGeometry.reciprocal (TileApprox.chart F x) * TileApprox.chart F z)

theorem inverse_pair (x : Vec F) (hx : ∀ v, mixedEmbedding.normAtPlace v (TileApprox.chart F x) ≠ 0)
    (y : Vec F) : inverse x (pair F x y) = y := by
  rw [inverse,pair,ContinuousLinearEquiv.apply_symm_apply,
    ← mul_assoc,HeadGeometry.reciprocal_mul hx,one_mul,ContinuousLinearEquiv.symm_apply_apply]

def kernel (x : ↥(P.Z (p.left i))) (z : Vec F) :=
  |(action x.val).det|⁻¹ * P.ρ (p.right i) (inverse x.val z)

def density (z : Vec F) := ∫ x, kernel P p i x z ∂source P (p.left i)

theorem kernel_nonneg (x : ↥(P.Z (p.left i))) (z : Vec F) : 0 ≤ kernel P p i x z :=
  mul_nonneg (by positivity) (WeightedDensity.nonneg P _ _)

include hu

theorem continuous_kernel : Continuous (Function.uncurry (kernel P p i)) := by
  let h := (TileApprox.chart F).continuous.comp
    (continuous_subtype_val (p := fun x => x ∈ P.Z (p.left i)))
  have hr := (HeadGeometry.continuousOn_reciprocal
    (Z := TileApprox.chart F '' P.Z (p.left i)) (by
      rintro _ ⟨x,hx,rfl⟩
      exact hu _ x hx)).comp_continuous h (fun x => ⟨_,x.property,rfl⟩)
  have hd := ContinuousLinearMap.continuous_det.comp
    (continuous_action (F := F) |>.comp
      (continuous_subtype_val (p := fun x => x ∈ P.Z (p.left i))))
  exact ((hd.abs.inv₀ (fun x => abs_ne_zero.mpr (det_ne _ (hu _ _ x.property)))).comp
    continuous_fst).mul ((P.lip _).continuous.comp ((TileApprox.chart F).symm.continuous.comp
      ((hr.comp continuous_fst).mul ((TileApprox.chart F).continuous.comp continuous_snd))))

theorem continuous_density : Continuous (density P p i) := by
  letI : CompactSpace ↥(P.Z (p.left i)) := isCompact_iff_compactSpace.mp (P.compact _)
  have hh := (continuous_kernel P p hu i).comp
    (continuous_swap (X := Vec F) (Y := ↥(P.Z (p.left i))))
  have h : Continuous (Function.uncurry (fun z x => kernel P p i x z)) := by
    simpa only [Function.comp_def,Function.uncurry_def,Prod.fst_swap,Prod.snd_swap] using hh
  have h' := continuous_parametric_integral_of_continuous
    (μ := source P (p.left i)) h isCompact_univ
  simpa only [setIntegral_univ,density] using h'

theorem kernel_integrable (z : Vec F) :
    Integrable (fun x => kernel P p i x z) (source P (p.left i)) := by
  letI : CompactSpace ↥(P.Z (p.left i)) := isCompact_iff_compactSpace.mp (P.compact _)
  exact ((continuous_kernel P p hu i).comp (continuous_id.prodMk (continuous_const (y := z)))).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

theorem kernel_nonzero (x : ↥(P.Z (p.left i))) {y : Vec F}
    (hy : 0 < P.ρ (p.right i) y) :
    kernel P p i x (pair F x.val y) ≠ 0 := by
  rw [kernel,inverse_pair _ (hu _ _ x.property)]
  exact mul_ne_zero (inv_ne_zero (abs_ne_zero.mpr (det_ne _ (hu _ _ x.property)))) hy.ne'

theorem positive_of_kernel (hs : ∀ j, P.Z j ⊆ (P.μ j).support)
    (x : ↥(P.Z (p.left i))) (z : Vec F) (hx : kernel P p i x z ≠ 0) :
    0 < density P p i z := by
  letI := source_positive P hs (p.left i)
  have h : Continuous (fun a => kernel P p i a z) := by
    have he := (continuous_kernel P p hu i).comp
      (continuous_id.prodMk (continuous_const (y := z)))
    simpa only [Function.comp_def,Function.uncurry_def,id_eq] using he
  unfold density
  exact integral_pos_of_integrable_nonneg_nonzero (x := x) h
    (kernel_integrable P p hu i z) (fun a => kernel_nonneg P p i a z) hx

theorem positive (hs : ∀ j, P.Z j ⊆ (P.μ j).support)
    {x y : Vec F} (hx : x ∈ P.Z (p.left i)) (hy : 0 < P.ρ (p.right i) y) :
    0 < density P p i (pair F x y) :=
  positive_of_kernel P p hu i hs ⟨x,hx⟩ _ (kernel_nonzero P p hu i ⟨x,hx⟩ hy)

theorem kernel_measure (x : ↥(P.Z (p.left i))) {A : Set (Vec F)} (hA : MeasurableSet A) :
    P.μ (p.right i) (pair F x.val ⁻¹' A) =
      ∫⁻ z in A, ENNReal.ofReal (kernel P p i x z) := by
  let f := action x.val
  let g := fun z => ENNReal.ofReal (P.ρ (p.right i) (inverse x.val z))
  have hg : Measurable g := ((P.lip _).continuous.comp ((TileApprox.chart F).symm.continuous.comp
    (continuous_const.mul (TileApprox.chart F).continuous))).measurable.ennreal_ofReal
  have hmap : Measure.map f volume = ENNReal.ofReal |f.det|⁻¹ • volume := by
    rw [← abs_inv]
    exact Measure.map_linearMap_addHaar_eq_smul_addHaar volume
      (f := f.toLinearMap) (det_ne x.val (hu _ _ x.property))
  have he := setLIntegral_map (μ := volume) hA hg f.continuous.measurable
  rw [hmap,Measure.restrict_smul,lintegral_smul_measure,smul_eq_mul,← lintegral_const_mul _ hg] at he
  have hm : Measurable (pair F x.val) := f.continuous.measurable
  rw [WeightedDensity.measure_eq,withDensity_apply _ (hm hA)]
  refine Eq.trans ?_ (he.symm.trans ?_)
  · refine lintegral_congr fun y => ?_
    change ENNReal.ofReal (P.ρ (p.right i) y) =
      ENNReal.ofReal (P.ρ (p.right i) (inverse x.val (pair F x.val y)))
    rw [inverse_pair _ (hu _ _ x.property)]
  · refine lintegral_congr fun z => ?_
    exact (ENNReal.ofReal_mul (show 0 ≤ |f.det|⁻¹ by positivity)).symm

theorem measure_density :
    μ P p i = volume.withDensity (fun z => ENNReal.ofReal (density P p i z)) := by
  letI := P.prob (p.right i)
  ext A hA
  have hp := (continuous_pair F).measurable hA
  rw [μ,limitLaw_eq, Measure.map_apply (continuous_pair F).measurable hA,
    Measure.prod_apply hp,← source_map P (p.left i),
    lintegral_map (measurable_measure_prodMk_left hp) measurable_subtype_coe,
    withDensity_apply _ hA]
  have he := lintegral_lintegral_swap (μ := source P (p.left i)) (ν := volume.restrict A)
    (f := fun x z => ENNReal.ofReal (kernel P p i x z))
    (continuous_kernel P p hu i).measurable.ennreal_ofReal.aemeasurable
  refine Eq.trans ?_ (he.trans ?_)
  · exact lintegral_congr fun x => kernel_measure P p hu i x hA
  · exact lintegral_congr fun z => (ofReal_integral_eq_lintegral_ofReal
      (kernel_integrable P p hu i z) (ae_of_all _ fun x => kernel_nonneg P p i x z)).symm

omit hu in
theorem pair_inverse (x : Vec F)
    (hx : ∀ v, mixedEmbedding.normAtPlace v (TileApprox.chart F x) ≠ 0)
    (z : Vec F) : pair F x (inverse x z) = z := by
  rw [pair,inverse,ContinuousLinearEquiv.apply_symm_apply,← mul_assoc,
    mul_comm _ (HeadGeometry.reciprocal _),HeadGeometry.reciprocal_mul hx,
    one_mul,ContinuousLinearEquiv.symm_apply_apply]

theorem density_off (z : Vec F) (hz : z ∉ region P p i) : density P p i z = 0 := by
  have h (x : ↥(P.Z (p.left i))) : kernel P p i x z = 0 := by
    have hn : inverse x.val z ∉ P.Z (p.right i) := by
      intro hy
      exact hz ⟨(x.val,inverse x.val z),⟨x.property,hy⟩,pair_inverse _ (hu _ _ x.property) z⟩
    rw [kernel,P.off _ _ hn,mul_zero]
  simp only [density,h,integral_zero]

theorem density_compact : HasCompactSupport (density P p i) :=
  HasCompactSupport.intro' (compact_region P p i) (compact_region P p i).isClosed
    (fun z hz => density_off P p hu i z hz)

theorem density_real (A : Set (Vec F)) (hA : MeasurableSet A) :
    (μ P p i).real A = ∫ z in A, density P p i z := by
  have hi := (continuous_density P p hu i).integrable_of_hasCompactSupport
    (μ := volume) (density_compact P p hu i)
  have hn (z : Vec F) : 0 ≤ density P p i z :=
    integral_nonneg fun x => kernel_nonneg P p i x z
  rw [measureReal_def,measure_density P p hu i,withDensity_apply _ hA,
    ← ofReal_integral_eq_lintegral_ofReal hi.integrableOn (ae_of_all _ hn),
    ENNReal.toReal_ofReal (integral_nonneg hn)]

end PairedSupport

#print axioms PairedSupport.continuous_density
#print axioms PairedSupport.positive
#print axioms PairedSupport.measure_density
#print axioms PairedSupport.density_off
#print axioms PairedSupport.density_real
