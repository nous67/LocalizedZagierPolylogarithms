import DirectRatioDelta

/-!
# Integrating the frozen coordinates

The additional measure can be a point mass, the product of the
coordinate laws, or a different finite measure on the same support.
-/
noncomputable section
open Finset Filter NumberField WeightFive.FourierCount GlobalSieve MeasureTheory Metric
open NumberField.mixedEmbedding (mixedSpace normAtPlace)
open MainData HeadGeometry JointPhysical
open scoped Classical Topology
namespace DirectLabels.Groups
set_option maxHeartbeats 850000
set_option synthInstance.maxHeartbeats 210000
set_option synthInstance.maxSize 300

variable {C : Type} [Fintype C] {r : ℕ} (G : Groups C r) (T : Finset C) (h : T.card < r)
    {F : Type} [Field F] [NumberField F] (P : Family (Axis F) C)
    (d : Coeff F) (f : (C → Vec F) → ℝ)
    (hP : ∀ i : C, ∀ x ∈ P.Z i, ∀ v, normAtPlace v (TileApprox.chart F x) ≠ 0)
    (hf : ContinuousOn f (Set.univ.pi P.Z))

def fiveLaw : Measure (G.Params T F) :=
  (Measure.pi fun i => P.μ ((G.x T h).tail i)).prod
    ((Measure.pi fun i => P.μ ((G.y T h).tail i)).prod
    ((Measure.pi fun i => P.μ ((G.z T h).tail i)).prod
    ((P.μ (G.x T h).head).prod (P.μ (G.y T h).head))))

theorem five_prob : IsProbabilityMeasure (G.fiveLaw T h P) := by
  letI hμ (i : C) : IsProbabilityMeasure (P.μ i) := P.prob _
  unfold fiveLaw
  infer_instance

theorem region_compact : IsCompact (G.region T h P) :=
  (isCompact_univ_pi P.compact).prod <| (compact P _).prod <| (compact P _).prod <|
    (compact P _).prod <| (P.compact _).prod (P.compact _)

omit [Fintype C] in
private theorem product_ae {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [TopologicalSpace X] [TopologicalSpace Y] [T2Space X] [T2Space Y]
    [BorelSpace X] [BorelSpace Y] {μ : Measure X} {ν : Measure Y} [SFinite ν]
    {K : Set X} {L : Set Y} (hK : IsCompact K) (hL : IsCompact L)
    (hk : ∀ᵐ x ∂μ, x ∈ K) (hl : ∀ᵐ y ∂ν, y ∈ L) :
    ∀ᵐ p ∂μ.prod ν, p ∈ K ×ˢ L := by
  apply (Measure.ae_prod_mem_iff_ae_ae_mem (hK.measurableSet.prod hL.measurableSet)).mpr
  filter_upwards [hk] with x hx
  filter_upwards [hl] with y hy
  exact ⟨hx,hy⟩

variable (ν : Measure (C → Vec F)) [IsFiniteMeasure ν] (hν : ∀ᵐ x ∂ν, x ∈ Set.univ.pi P.Z)

omit [IsFiniteMeasure ν] in
include hν in
theorem region_ae : ∀ᵐ p ∂ν.prod (G.fiveLaw T h P), p ∈ G.region T h P := by
  letI hμ (i : C) : IsProbabilityMeasure (P.μ i) := P.prob _
  letI hv := G.five_prob T h P
  let x := G.x T h
  let y := G.y T h
  let z := G.z T h
  have h₁ := (P.compact x.head).prod (P.compact y.head)
  have h₂ := (compact P z).prod h₁
  have h₃ := (compact P y).prod h₂
  have h₄ := (compact P x).prod h₃
  exact product_ae (isCompact_univ_pi P.compact) h₄ hν <|
    product_ae (compact P x) h₃ (tail_ae P x) <|
    product_ae (compact P y) h₂ (tail_ae P y) <|
    product_ae (compact P z) h₁ (tail_ae P z) <|
    product_ae (P.compact x.head) (P.compact y.head)
      (GridIntegral.ae_support P _) (GridIntegral.ae_support P _)

def conditionalBall (x : C → Vec F) (ε : ℝ) : ℝ :=
  ((volume.real (ball (0:E F) ε))⁻¹ •
    (∫ p, ∫ t, G.marked T h d f ε (x,p) t ∂P.μ (G.z T h).head ∂G.fiveLaw T h P)).re

def integratedBall (ε : ℝ) : ℝ :=
  ((volume.real (ball (0:E F) ε))⁻¹ •
    (∫ p, ∫ t, G.marked T h d f ε p t ∂P.μ (G.z T h).head ∂ν.prod (G.fiveLaw T h P))).re

private theorem fubini_re {U V : Type*} [MeasurableSpace U] [MeasurableSpace V]
    {μ : Measure U} {ρ : Measure V} [IsFiniteMeasure μ] [IsFiniteMeasure ρ]
    (g : U → V → ℂ) (q : U → ℝ) (hi : Integrable (Function.uncurry g) (μ.prod ρ))
    (he : ∀ x, Integrable (g x) ρ → q x = (∫ y, g x y ∂ρ).re) :
    (∫ x, q x ∂μ) = (∫ p, g p.1 p.2 ∂μ.prod ρ).re := by
  change _ = (∫ p, Function.uncurry g p ∂μ.prod ρ).re
  rw [integral_prod _ hi]
  refine Eq.trans ?_ (integral_re hi.integral_prod_left)
  exact integral_congr_ae (hi.prod_right_ae.mono he)

include hP hf
include hν in
theorem density_fubini :
    (∫ x, G.density T h P d f x ∂ν) =
      (∫ p, G.densityAt T h P d f p.1 p.2 ∂ν.prod (G.fiveLaw T h P)).re := by
  letI hμ (i : C) : IsProbabilityMeasure (P.μ i) := P.prob _
  letI hv := G.five_prob T h P
  let σ := ν.prod (G.fiveLaw T h P)
  have hK := G.region_compact T h P
  have hs := G.region_ae T h P ν hν
  have hi := (G.densityAt_continuous T h P d f hP hf).integrableOn_compact (μ:=σ) hK
  rw [IntegrableOn,Measure.restrict_eq_self_of_ae_mem hs] at hi
  refine fubini_re (G.densityAt T h P d f) (G.density T h P d f) hi ?_
  intro x hx
  have hh := JointIntegral.nested (Measure.pi fun i => P.μ ((G.x T h).tail i))
    (Measure.pi fun i => P.μ ((G.y T h).tail i))
    (Measure.pi fun i => P.μ ((G.z T h).tail i))
    (P.μ (G.x T h).head) (P.μ (G.y T h).head)
    (f:=fun p => G.densityAt T h P d f x p) hx
  unfold density
  exact congrArg Complex.re hh.symm

include hν in
theorem integratedBall_limit :
    Tendsto (G.integratedBall T h P d f ν) (𝓝[>] (0 : ℝ))
      (𝓝 (∫ x, G.density T h P d f x ∂ν)) := by
  letI hμ (i : C) : IsProbabilityMeasure (P.μ i) := P.prob _
  letI hv := G.five_prob T h P
  let σ := ν.prod (G.fiveLaw T h P)
  have hK := G.region_compact T h P
  have hs := G.region_ae T h P ν hν
  have hl := JointDeltaAverage.convergence σ hK hs (G.shiftedDensity T h P d f)
    (G.shiftedDensity_continuous T h P d f hP hf)
  simp only [shifted_zero] at hl
  rw [G.density_fubini T h P d f hP hf ν hν]
  refine (Complex.continuous_re.continuousAt.tendsto.comp hl).congr' (Eventually.of_forall ?_)
  intro ε
  simp only [Function.comp_apply,JointDeltaAverage.avg,integral_smul,integratedBall]
  apply congrArg Complex.re
  apply congrArg (_ • ·)
  apply integral_congr_ae
  filter_upwards [hs] with p hp
  exact (G.head_eq T h P d f hP ε p hp).symm

theorem conditionalBall_limit (x : C → Vec F) (hx : x ∈ Set.univ.pi P.Z) :
    Tendsto (G.conditionalBall T h P d f x) (𝓝[>] (0 : ℝ)) (𝓝 (G.density T h P d f x)) := by
  letI hv := G.five_prob T h P
  have hl := G.integratedBall_limit T h P d f hP hf (Measure.dirac x) (by simpa using hx)
  rw [integral_dirac] at hl
  refine hl.congr' (Eventually.of_forall fun ε => ?_)
  rw [integratedBall,conditionalBall,Measure.dirac_prod]
  simp only [MeasurableEmbedding.integral_map (measurableEmbedding_prodMk_left x)]

end DirectLabels.Groups
#print axioms DirectLabels.Groups.region_ae
#print axioms DirectLabels.Groups.integratedBall_limit
#print axioms DirectLabels.Groups.conditionalBall_limit
