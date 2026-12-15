import DeltaProduct

/-!
# Small balls for the independent product laws

At every radius the six-fold integral equals the integral on paired
products. Projecting the supports first permits tests which are continuous
only on the compact image of the elementary product set.
-/
noncomputable section
open NumberField Finset Filter MeasureTheory WeightFive.FourierCount Metric
open scoped Classical Topology
namespace JointDelta
open GlobalSieve MainData CenterFamily HeadGeometry PairedOne JointPhysical
set_option maxHeartbeats 780000
set_option synthInstance.maxHeartbeats 70000

variable {F : Type} [Field F] [NumberField F] {C : Type*}
  (P : Family (Axis F) C) {k l m : ℕ} (q : Data F) (d : Coeff F)
  (x : Labels C k) (y : Labels C l) (z : Labels C m)
  {ι₁ ι₂ ι₃ : Type*} [Fintype ι₁] [Fintype ι₂] [Fintype ι₃]
  (s : ι₁ ⊕ ι₁ ≃ Option (Fin k)) (t : ι₂ ⊕ ι₂ ≃ Option (Fin l))
  (v : ι₃ ⊕ ι₃ ≃ Option (Fin m))
  (φ : FreePairs.Output F ι₁ ι₂ ι₃ → ℝ)

theorem support_compact : IsCompact (JointPullback.support P x y z) := by
  let S {n : ℕ} (a : Labels C n) := Set.univ.pi fun i => P.Z (BlockIntegral.label a.head a.tail i)
  have hs {n : ℕ} (a : Labels C n) : IsCompact (S a) := isCompact_univ_pi fun _ => P.compact _
  have he : JointPullback.support P x y z = S x ×ˢ S y ×ˢ S z := by
    ext p
    simp only [JointPullback.support, S, Set.mem_setOf_eq, Set.mem_prod, Set.mem_univ_pi]
  rw [he]
  exact (hs x).prod ((hs y).prod (hs z))

private theorem ae_prod {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} [SFinite ν] {K : Set X} {L : Set Y}
    (hK : MeasurableSet K) (hL : MeasurableSet L)
    (hk : ∀ᵐ x ∂μ, x ∈ K) (hl : ∀ᵐ y ∂ν, y ∈ L) :
    ∀ᵐ p ∂μ.prod ν, p ∈ K ×ˢ L := by
  apply (Measure.ae_prod_mem_iff_ae_ae_mem (hK.prod hL)).mpr
  filter_upwards [hk] with x hx
  filter_upwards [hl] with y hy
  exact ⟨hx,hy⟩

theorem six_support : ∀ᵐ p ∂sixLaw P x y z, assemble p ∈ JointPullback.support P x y z := by
  letI hμ (i : C) : IsProbabilityMeasure (P.μ i) := P.prob _
  have h₁ := ae_prod (P.compact y.head).measurableSet (P.compact z.head).measurableSet
    (GridIntegral.ae_support P _) (GridIntegral.ae_support P _)
  have h₂ := ae_prod (P.compact x.head).measurableSet
    ((P.compact y.head).prod (P.compact z.head)).measurableSet (GridIntegral.ae_support P _) h₁
  have hS := (P.compact x.head).prod ((P.compact y.head).prod (P.compact z.head))
  have h₃ := ae_prod (compact P z).measurableSet hS.measurableSet (tail_ae P z) h₂
  have h₄ := ae_prod (compact P y).measurableSet ((compact P z).prod hS).measurableSet (tail_ae P y) h₃
  have h₅ := ae_prod (compact P x).measurableSet
    ((compact P y).measurableSet.prod ((compact P z).measurableSet.prod hS.measurableSet)) (tail_ae P x) h₄
  filter_upwards [h₅] with p hp
  exact tuple_mem P x y z (p.1,p.2.1,p.2.2.1,p.2.2.2.1,p.2.2.2.2.1) _
    ⟨hp.1,hp.2.1,hp.2.2.1,hp.2.2.2.1,hp.2.2.2.2.1⟩ hp.2.2.2.2.2

omit [Fintype ι₁] [Fintype ι₂] [Fintype ι₃] in
theorem project_cont (F : Type) [Field F] [NumberField F] :
    Continuous (FreePairs.project F (JointPaired.slots s t v)) := by
  unfold FreePairs.project FreePairs.group FreePairs.pair
  fun_prop

def image : Set (FreePairs.Output F ι₁ ι₂ ι₃) :=
  FreePairs.project F (JointPaired.slots s t v) '' JointPullback.support P x y z

omit [Fintype ι₁] [Fintype ι₂] [Fintype ι₃] in
theorem image_compact : IsCompact (image P x y z s t v) :=
  (support_compact P x y z).image (project_cont s t v F)

theorem image_support :
    ∀ᵐ a ∂pairedLaw P x y z s t v, a ∈ image P x y z s t v := by
  have h := push P x y z s t v
  rw [← h.map_eq]
  apply (ae_map_iff h.measurable.aemeasurable (p := fun a => a ∈ image P x y z s t v)
    (image_compact P x y z s t v).measurableSet).mpr
  filter_upwards [six_support P x y z] with p hp
  exact Set.mem_image_of_mem _ hp

def marked (r : ℝ) (a : FreePairs.Output F ι₁ ι₂ ι₃) : ℂ :=
  if signed q a ∈ ball 0 r then series d * (φ a : ℂ) else 0

def ballValue (ν : Measure (FreePairs.Output F ι₁ ι₂ ι₃)) (r : ℝ) : ℝ :=
  ((volume.real (ball (0:E F) r))⁻¹ • (∫ a, marked q d φ r a ∂ν)).re

theorem integrable (hφ : ContinuousOn φ (image P x y z s t v)) (r : ℝ) :
    Integrable (marked q d φ r) (pairedLaw P x y z s t v) := by
  letI hl (a b : C) : IsProbabilityMeasure (law P a b) := prob P a b
  letI : IsProbabilityMeasure (pairedLaw P x y z s t v) := by
    unfold pairedLaw groupLaw
    infer_instance
  have hc : ContinuousOn (fun a => series d * (φ a : ℂ)) (image P x y z s t v) :=
    continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn hφ)
  have hi := hc.integrableOn_compact (μ:=pairedLaw P x y z s t v) (image_compact P x y z s t v)
  rw [IntegrableOn,Measure.restrict_eq_self_of_ae_mem (image_support P x y z s t v)] at hi
  have ht : Continuous (signed (ι₁:=ι₁) (ι₂:=ι₂) (ι₃:=ι₃) q) := by
    unfold signed
    fun_prop
  exact hi.indicator (measurableSet_ball.preimage ht.measurable)

theorem push_average (hφ : ContinuousOn φ (image P x y z s t v)) (r : ℝ) :
    ballValue q d φ (pairedLaw P x y z s t v) r =
      average P q d x y z (φ ∘ FreePairs.project F (JointPaired.slots s t v)) r := by
  letI hμ (i : C) : IsProbabilityMeasure (P.μ i) := P.prob _
  have h := push P x y z s t v
  have hi := integrable P q d x y z s t v φ hφ r
  have hi' := h.integrable_comp_of_integrable hi
  have he := six (Measure.pi fun j => P.μ (x.tail j)) (Measure.pi fun j => P.μ (y.tail j))
    (Measure.pi fun j => P.μ (z.tail j)) (P.μ x.head) (P.μ y.head) (P.μ z.head) hi'
  unfold ballValue average
  apply congrArg Complex.re
  apply congrArg (_ • ·)
  rw [← h.map_eq] at hi ⊢
  refine (integral_map h.measurable.aemeasurable hi.aestronglyMeasurable).trans (he.trans ?_)
  simp only [Function.comp_apply,assemble,marked,test,project_signed]

theorem paired (h : Valid P q z) (hφ : ContinuousOn φ (image P x y z s t v)) :
    Tendsto (ballValue q d φ (pairedLaw P x y z s t v)) (𝓝[>] (0:ℝ))
      (𝓝 (JointContinuous.value P q d x y z
        (φ ∘ FreePairs.project F (JointPaired.slots s t v)))) := by
  have hc := hφ.comp (project_cont s t v F).continuousOn (fun _ ha => Set.mem_image_of_mem _ ha)
  exact (smallBall P q d x y z _ h hc).congr' (Eventually.of_forall fun r =>
    (push_average P q d x y z s t v φ hφ r).symm)

end JointDelta
#print axioms JointDelta.six_support
#print axioms JointDelta.image_support
#print axioms JointDelta.push_average
#print axioms JointDelta.paired
