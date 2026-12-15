import SliceShift

/-!
# Smooth projected averages from one common kernel

Work on a finite-dimensional space of allowed shifts and project it onto
the active variables of a term. In split coordinates, a locally integrable
term pulls back to a locally integrable function, even for a nontrivial
kernel of the projection. Convolution on the shift space then descends
through the projection. This avoids differentiating any input density.
-/
noncomputable section
open MeasureTheory Filter Metric Function
open ContinuousLinearMap (lsmul)
open scoped Classical Topology Convolution ContDiff
namespace SliceMollify
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 180000

variable {V W : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    (p : V →L[ℝ] W) (L : W →L[ℝ] V) (h : RightInverse L p)

def split (h : RightInverse L p) : V ≃L[ℝ] W × ↥(LinearMap.ker p.toLinearMap) where
  toFun x := (p x, ⟨x - L (p x), by
    change p (x - L (p x)) = 0
    rw [map_sub,h (p x),sub_self]⟩)
  invFun y := y.2.val + L y.1
  left_inv x := sub_add_cancel x _
  right_inv y := by
    have hy : p y.2.val = 0 := y.2.property
    have he : p (y.2.val + L y.1) = y.1 := by rw [map_add,hy,h _,zero_add]
    exact Prod.ext he (Subtype.ext (by simp only [he,add_sub_cancel_right]))
  map_add' x y := by
    refine Prod.ext (map_add p x y) (Subtype.ext ?_)
    change x + y - L (p (x+y)) = (x - L (p x)) + (y - L (p y))
    rw [map_add,map_add]
    abel
  map_smul' c x := by
    refine Prod.ext (map_smul p c x) (Subtype.ext ?_)
    change c • x - L (p (c • x)) = c • (x - L (p x))
    rw [map_smul,map_smul,smul_sub]
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

variable [FiniteDimensional ℝ V] [FiniteDimensional ℝ W]
    [MeasurableSpace V] [BorelSpace V] [MeasurableSpace W] [BorelSpace W]
    (μ : Measure V) (ν : Measure W) [μ.IsAddHaarMeasure] [ν.IsAddHaarMeasure]

include L h in
theorem pull {g : W → ℝ} (hg : LocallyIntegrable g ν) :
    LocallyIntegrable (g ∘ p) μ := by
  let e := split p L h
  let η : Measure ↥(LinearMap.ker p.toLinearMap) := Measure.addHaar
  letI := e.isAddHaarMeasure_map μ
  apply (locallyIntegrable_map_homeomorph e.toHomeomorph (f := g ∘ Prod.fst) (μ := μ)).mp
  change LocallyIntegrable (g ∘ Prod.fst) (μ.map e)
  rw [Measure.isAddLeftInvariant_eq_smul (μ.map e) (ν.prod η)]
  apply locallyIntegrable_iff.mpr
  intro K hk
  rw [IntegrableOn,Measure.restrict_smul]
  apply Integrable.smul_measure_nnreal
  have hK : K ⊆ (Prod.fst '' K) ×ˢ (Prod.snd '' K) :=
    fun z hz => ⟨Set.mem_image_of_mem _ hz,Set.mem_image_of_mem _ hz⟩
  have hs : IsFiniteMeasure (η.restrict (Prod.snd '' K)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact (hk.image continuous_snd).measure_lt_top⟩
  apply Integrable.mono_measure _ (Measure.restrict_mono hK le_rfl)
  rw [← Measure.prod_restrict]
  exact (hg.integrableOn_isCompact (hk.image continuous_fst)).comp_fst _

include L h in
theorem descend {q : W → Prop} (hq : ∀ᵐ x ∂μ, q (p x)) : ∀ᵐ y ∂ν, q y := by
  let e := split p L h
  let η : Measure ↥(LinearMap.ker p.toLinearMap) := Measure.addHaar
  letI := e.isAddHaarMeasure_map μ
  have hh : ∀ᵐ x ∂μ.map e, q x.1 := e.toHomeomorph.measurableEmbedding.ae_map_iff.mpr hq
  have hh' := (Measure.absolutelyContinuous_isAddHaarMeasure (ν.prod η) (μ.map e)).ae_le hh
  filter_upwards [Measure.ae_ae_of_ae_prod hh'] with y hy
  exact hy.exists.choose_spec

/-- Integrate all terms against the same bump on the shift space V. -/
def average (φ : ContDiffBump (0 : V)) (g : W → ℝ) (y : W) :=
  ∫ u, φ.normed μ u * g (y - p u) ∂μ

omit [FiniteDimensional ℝ W] [BorelSpace V] [MeasurableSpace W] [BorelSpace W] [μ.IsAddHaarMeasure] in
theorem average_project (φ : ContDiffBump (0 : V)) (g : W → ℝ) (x : V) :
    average p μ φ g (p x) = (φ.normed μ ⋆[lsmul ℝ ℝ, μ] (g ∘ p)) x := by
  simp only [average, convolution_def, ContinuousLinearMap.lsmul_apply, smul_eq_mul,
    Function.comp_apply,map_sub]

include L h in
theorem average_integrable (φ : ContDiffBump (0 : V)) {g : W → ℝ}
    (hg : LocallyIntegrable g ν) (y : W) :
    Integrable (fun u => φ.normed μ u * g (y - p u)) μ := by
  have hh := ((φ.hasCompactSupport_normed (μ := μ)).convolutionExists_left (lsmul ℝ ℝ)
    φ.continuous_normed (pull p L h μ ν hg) (L y)).integrable
  simpa only [ContinuousLinearMap.lsmul_apply,smul_eq_mul,Function.comp_apply,map_sub,h y] using hh

include L h in
theorem smooth (φ : ContDiffBump (0 : V)) {g : W → ℝ}
    (hg : LocallyIntegrable g ν) : ContDiff ℝ ∞ (average p μ φ g) := by
  have hh : ContDiff ℝ ∞ (φ.normed μ ⋆[lsmul ℝ ℝ, μ] (g ∘ p)) :=
    φ.hasCompactSupport_normed.contDiff_convolution_left (lsmul ℝ ℝ)
      φ.contDiff_normed (pull p L h μ ν hg)
  have he : average p μ φ g = (φ.normed μ ⋆[lsmul ℝ ℝ, μ] (g ∘ p)) ∘ L := by
    funext y
    rw [Function.comp_apply,← average_project,h y]
  rw [he]
  exact hh.comp L.contDiff

include L h in
theorem converge {ι : Type} {l : Filter ι} {φ : ι → ContDiffBump (0 : V)} {K : ℝ}
    (ho : Tendsto (fun i => (φ i).rOut) l (𝓝 0))
    (hi : ∀ᶠ i in l, (φ i).rOut ≤ K * (φ i).rIn)
    {g : W → ℝ} (hg : LocallyIntegrable g ν) :
    ∀ᵐ y ∂ν, Tendsto (fun i => average p μ (φ i) g y) l (𝓝 (g y)) := by
  apply descend p L h μ ν
  simp only [average_project]
  exact ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable
    ho hi (pull p L h μ ν hg)

end SliceMollify
#print axioms SliceMollify.pull
#print axioms SliceMollify.descend
#print axioms SliceMollify.smooth
#print axioms SliceMollify.converge
