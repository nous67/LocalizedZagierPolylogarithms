import PairWeakLogs

/-!
# Transporting a.e. identities and local L² through the logarithmic chart
-/
noncomputable section
open Filter MeasureTheory Metric NumberField
open scoped Classical Topology NNReal ENNReal
namespace DirectBox
set_option synthInstance.maxHeartbeats 230000
set_option maxHeartbeats 2500000

section
variable {E D : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup D] [NormedSpace ℝ D]
  [FiniteDimensional ℝ D] [MeasurableSpace D] [BorelSpace D]
  (μ : Measure E) (ν : Measure D) [μ.IsAddHaarMeasure] [ν.IsAddHaarMeasure]
  (e : D ≃L[ℝ] E)

include e

theorem null_change {s : Set E} {g : E → D}
    (hd : DifferentiableOn ℝ g s) (hs : μ s = 0) : ν (g '' s) = 0 := by
  have hh := addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero μ
    (e.differentiable.comp_differentiableOn hd) hs
  rw [Set.image_comp, e.image_eq_preimage] at hh
  letI := e.symm.isAddHaarMeasure_map μ
  apply Measure.absolutelyContinuous_isAddHaarMeasure ν (μ.map e.symm)
  have hem : MeasurableEmbedding e.symm := e.symm.toHomeomorph.measurableEmbedding
  rwa [hem.map_apply]

theorem change_ae {s : Set E} {t : Set D} {g : E → D} {f : D → E}
    (hd : DifferentiableOn ℝ g s) (hg : Set.MapsTo f t s) (hi : Set.LeftInvOn g f t)
    {q : E → Prop} (hq : ∀ᵐ x ∂μ.restrict s, q x)
    (hs : MeasurableSet s) (ht : MeasurableSet t) :
    ∀ᵐ u ∂ν.restrict t, q (f u) := by
  rw [ae_restrict_iff' hs, ae_iff] at hq
  rw [ae_restrict_iff' ht, ae_iff]
  have sub : {x | ¬ (x ∈ s → q x)} ⊆ s := fun _ h => (_root_.not_imp.mp h).1
  apply measure_mono_null _ (null_change μ ν e (hd.mono sub) hq)
  intro u hu
  obtain ⟨hut, hn⟩ := _root_.not_imp.mp hu
  exact ⟨f u, fun h => hn (h (hg hut)), hi hut⟩

omit [FiniteDimensional ℝ D] in
theorem change_integrable {s : Set E} {g : E → D} {f : D → E} {r : E → ℝ}
    (ho : IsOpen s) (hd : ∀ x ∈ s, ContDiffAt ℝ 1 g x) (hi : Set.LeftInvOn f g s)
    {K : Set E} (hk : IsCompact K) (hs : K ⊆ s) (hr : IntegrableOn r K μ) :
    IntegrableOn (r ∘ f) (g '' K) ν := by
  let G := e ∘ g
  have hG : ∀ x ∈ s, ContDiffAt ℝ 1 G x :=
    fun x hx => e.contDiff.contDiffAt.comp x (hd x hx)
  have hdG : ContDiffOn ℝ 1 G s :=
    fun x hx => (hG x hx).contDiffWithinAt
  have hc : ContinuousOn (fun x => |(fderiv ℝ G x).det|) K :=
    (ContinuousLinearMap.continuous_det.comp_continuousOn
      ((hdG.continuousOn_fderiv_of_isOpen ho le_rfl).mono hs)).abs
  have hf : Set.InjOn G K := fun _ hx _ hy he =>
    hi.injOn (hs hx) (hs hy) (e.injective he)
  let R : E → ℝ := fun y => r (f (e.symm y))
  have ht : IntegrableOn R (G '' K) μ := by
    apply (integrableOn_image_iff_integrableOn_abs_det_fderiv_smul μ hk.measurableSet
      (fun x hx => ((hG x (hs hx)).differentiableAt le_rfl).hasFDerivAt.hasFDerivWithinAt)
      hf R).mpr
    apply (hr.continuousOn_mul hc hk).congr_fun _ hk.measurableSet
    intro x hx
    simp only [R, G, Function.comp_apply, e.symm_apply_apply, hi (hs hx), smul_eq_mul]
  letI := e.isAddHaarMeasure_map ν
  have hem : MeasurableEmbedding e := e.toHomeomorph.measurableEmbedding
  have ht' : IntegrableOn R (G '' K) (ν.map e) := by
    rw [Measure.isAddLeftInvariant_eq_smul (ν.map e) μ, IntegrableOn, Measure.restrict_smul]
    exact Integrable.smul_measure_nnreal ht
  rw [hem.integrableOn_map_iff, show G = _ from rfl, Set.image_comp,
    Set.preimage_image_eq _ e.injective] at ht'
  simpa only [R, Function.comp_def, e.symm_apply_apply] using ht'
end

variable (F : Type) [Field F] [NumberField F] {C : Type} [Fintype C]
theorem open_coord : IsOpen (coordOpen F C) :=
  isOpen_set_pi Set.finite_univ fun _ _ => isOpen_ball

theorem open_vec : IsOpen (vecOpen F C) :=
  isOpen_set_pi Set.finite_univ fun _ _ => isOpen_interior

theorem ae_exp_iff (q : (C → Vec F) → Prop) :
    (∀ᵐ x ∂volume.restrict (vecOpen F C), q x) ↔
      ∀ᵐ u ∂volume.restrict (coordOpen F C), q (expAll F u) := by
  letI : BorelSpace (C → Coord F) := Pi.borelSpace
  letI := haar_vec F (C := C)
  letI := haar_coord F (C := C)
  have hv : MeasurableSet (vecOpen F C) := (open_vec F).measurableSet
  have hc : MeasurableSet (coordOpen F C) := (open_coord F).measurableSet
  constructor
  · intro hq
    exact change_ae volume volume (identify F C).symm
      (fun x hx => ((logAll_smooth F hx).differentiableAt le_rfl).differentiableWithinAt)
      (expAll_mem F) (log_expAll F) hq hv hc
  · intro hq
    have h := change_ae volume volume (identify F C)
      (fun u _ => ((expAll_smooth F u).differentiableAt le_rfl).differentiableWithinAt)
      (logAll_mem F) (exp_logAll F) hq hc hv
    filter_upwards [h, ae_restrict_mem hv] with x hx hx'
    rwa [exp_logAll F hx'] at hx

theorem expAll_continuous : Continuous (expAll F (C := C)) :=
  continuous_iff_continuousAt.mpr fun x => (expAll_smooth F x).continuousAt

theorem exp_memLp {g : (C → Vec F) → ℝ} (hm : Measurable g)
    (hg : ∀ K ⊆ vecOpen F C, IsCompact K → MemLp g 2 (volume.restrict K))
    (K : Set (C → Coord F)) (hs : K ⊆ coordOpen F C) (hk : IsCompact K) :
    MemLp (g ∘ expAll F) 2 (volume.restrict K) := by
  letI : BorelSpace (C → Coord F) := Pi.borelSpace
  letI := haar_vec F (C := C)
  letI := haar_coord F (C := C)
  apply (memLp_two_iff_integrable_sq
    (hm.comp (expAll_continuous F).measurable).aestronglyMeasurable).mpr
  have hv := hk.image (expAll_continuous F)
  have he : expAll F '' K ⊆ vecOpen F C :=
    (Set.image_mono hs).trans (expAll_mem F).image_subset
  have hi : IntegrableOn (fun x => g x ^ 2) (expAll F '' K) volume :=
    (hg _ he hv).integrable_sq
  have h := change_integrable volume volume (identify F C).symm (open_vec F)
    (fun _ => logAll_smooth F) (exp_logAll F) hv he hi
  exact h.mono_set (fun u hu => ⟨expAll F u, Set.mem_image_of_mem _ hu, log_expAll F (hs hu)⟩)

open PairWeak GlobalSieve WeightFive.FourierCount

/-- Every L² component on the compact probability space has a representative
on the open logarithmic cube, locally in L² for ordinary Lebesgue measure.
The passage to this representative detects precisely zero classes. -/
theorem log_representative (P : Family (Axis F) C) (he : P.Z = fun _ => box F)
    (hp : ∀ i, ∀ x ∈ interior (P.Z i), 0 < P.ρ i x)
    {f : (∀ i, ↥(P.Z i)) → ℝ} (hf : MemLp f 2 (Measure.pi (source P))) :
    ∃ g : (C → Coord F) → ℝ, Measurable g ∧
      f =ᵐ[Measure.pi (source P)] g ∘ logAll F ∘ embed P ∧
      (∀ K ⊆ coordOpen F C, IsCompact K → MemLp g 2 (volume.restrict K)) ∧
      (f =ᵐ[Measure.pi (source P)] 0 ↔ g =ᵐ[volume.restrict (coordOpen F C)] 0) := by
  letI : BorelSpace (C → Coord F) := Pi.borelSpace
  obtain ⟨r,hm,hr,hk,hz⟩ := representative P hp hf
  have hc : inside P = vecOpen F C := by rw [inside, he, vecOpen]
  rw [hc] at hk hz
  refine ⟨r ∘ expAll F, hm.comp (expAll_continuous F).measurable, ?_, exp_memLp F hm hk, ?_⟩
  · apply hr.trans
    refine Eventually.of_forall fun x => congrArg r (funext fun i => ?_)
    exact (chart_logs F (show (embed P x) i ∈ box F from
      (congrFun he i) ▸ (x i).property)).symm
  · rw [hz]
    exact ae_exp_iff F (fun x => r x = 0)

end DirectBox
#print axioms DirectBox.ae_exp_iff
#print axioms DirectBox.exp_memLp
#print axioms DirectBox.log_representative
