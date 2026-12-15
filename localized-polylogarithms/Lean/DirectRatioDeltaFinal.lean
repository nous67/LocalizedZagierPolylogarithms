import DirectRatioDeltaEquation
import DirectRatioDeltaPush

/-!
# The density is a small-ball limit on the frozen product measure

Fix any strict subset of fewer than r labels. The comparison density
is the limit at zero of the weighted signed-equation distribution for
independent coordinates, with precisely those labels replaced by point
masses. The theorem holds for every supported prescription.
-/

noncomputable section
open Finset Filter NumberField WeightFive.FourierCount GlobalSieve MeasureTheory Metric
open NumberField.mixedEmbedding (mixedSpace normAtPlace)
open MainData HeadGeometry JointPhysical
open scoped Classical Topology
namespace DirectLabels.Groups
set_option maxHeartbeats 1050000
set_option synthInstance.maxHeartbeats 200000

variable {C : Type} [Fintype C] {r : ℕ} (G : Groups C r) (T : Finset C) (h : T.card < r)
    {F : Type} [Field F] [NumberField F] (P : Family (Axis F) C)
    (d : Coeff F) (f : (C → Vec F) → ℝ)
    (hP : ∀ i : C, ∀ x ∈ P.Z i, ∀ v, normAtPlace v (TileApprox.chart F x) ≠ 0)
    (hf : ContinuousOn f (Set.univ.pi P.Z))

def nestedBall (x : C → Vec F) (ε : ℝ) : ℝ :=
  ((volume.real (ball (0:E F) ε))⁻¹ •
    (∫ a, ∫ b, ∫ c, ∫ i, ∫ j, ∫ t, G.marked T h d f ε (x,a,b,c,i,j) t
      ∂P.μ (G.z T h).head ∂P.μ (G.y T h).head ∂P.μ (G.x T h).head
      ∂Measure.pi (fun j => P.μ ((G.z T h).tail j))
      ∂Measure.pi (fun j => P.μ ((G.y T h).tail j))
      ∂Measure.pi (fun j => P.μ ((G.x T h).tail j)))).re

include hP hf in
theorem nestedBall_limit (x : C → Vec F) (hx : x ∈ Set.univ.pi P.Z) :
    Tendsto (G.nestedBall T h P d f x) (𝓝[>] (0:ℝ)) (𝓝 (G.density T h P d f x)) := by
  letI hμ (i : C) : IsProbabilityMeasure (P.μ i) := P.prob _
  let a := G.x T h
  let b := G.y T h
  let c := G.z T h
  let embed := fun z : E F × G.Params T F => (z.1,x,z.2)
  have h₁ : Continuous embed := continuous_fst.prodMk ((continuous_const (y:=x)).prodMk continuous_snd)
  have h₂ : Set.MapsTo embed (Set.univ ×ˢ domain P a b c) (Set.univ ×ˢ G.region T h P) :=
    fun _ hp => ⟨hp.1,hx,hp.2⟩
  have hc := (G.shiftedDensity_continuous T h P d f hP hf).comp h₁.continuousOn h₂
  have hl := JointDeltaAverage.limit (Measure.pi fun j => P.μ (a.tail j))
    (Measure.pi fun j => P.μ (b.tail j)) (Measure.pi fun j => P.μ (c.tail j))
    (P.μ a.head) (P.μ b.head)
    (compact P a) (compact P b) (compact P c) (P.compact _) (P.compact _)
    (tail_ae P a) (tail_ae P b) (tail_ae P c) (GridIntegral.ae_support P _) (GridIntegral.ae_support P _)
    (fun y p => G.shiftedDensity T h P d f y (x,p)) hc
  simp only [shifted_zero,integral_smul] at hl
  refine (Complex.continuous_re.continuousAt.tendsto.comp hl).congr' (Eventually.of_forall ?_)
  intro ε
  simp only [Function.comp_apply,nestedBall]
  apply congrArg Complex.re
  apply congrArg (_ • ·)
  apply integral_congr_ae
  filter_upwards [tail_ae P a] with u hu
  apply integral_congr_ae
  filter_upwards [tail_ae P b] with v hv
  apply integral_congr_ae
  filter_upwards [tail_ae P c] with w hw
  apply integral_congr_ae
  filter_upwards [GridIntegral.ae_support P a.head] with i hi
  apply integral_congr_ae
  filter_upwards [GridIntegral.ae_support P b.head] with j hj
  exact (G.head_eq T h P d f hP ε (x,u,v,w,i,j) ⟨hx,hu,hv,hw,hi,hj⟩).symm

def fullBall (ν : Measure (C → Vec F)) (ε : ℝ) : ℝ :=
  ((series d).re / volume.real (ball (0:E F) ε)) *
    ∫ z in {z | G.fullEquation d z ∈ ball 0 ε}, f z ∂ν

theorem frozen_prob (x : C → Vec F) : IsProbabilityMeasure (frozenLaw T P x) := by
  letI hh (i : C) : IsProbabilityMeasure (if i ∈ T then Measure.dirac (x i) else P.μ i) := by
    split
    · infer_instance
    · exact P.prob _
  unfold frozenLaw
  infer_instance

theorem frozen_ae (x : C → Vec F) (hx : x ∈ Set.univ.pi P.Z) :
    ∀ᵐ z ∂frozenLaw T P x, z ∈ Set.univ.pi P.Z := by
  letI hμ (i : C) : IsProbabilityMeasure (P.μ i) := P.prob _
  let μ := fun i => if i ∈ T then Measure.dirac (x i) else P.μ i
  letI hh (i : C) : IsProbabilityMeasure (μ i) := by
    unfold μ; split <;> infer_instance
  simp only [frozenLaw,Set.mem_univ_pi,ae_all_iff]
  intro i
  apply (Measure.quasiMeasurePreserving_eval μ i).ae
  dsimp only [μ]
  split
  · simpa using Set.mem_univ_pi.mp hx i
  · exact GridIntegral.ae_support P _

include hf in
theorem fullBall_eq (x : C → Vec F) (hx : x ∈ Set.univ.pi P.Z) (ε : ℝ) :
    G.fullBall d f (frozenLaw T P x) ε = G.nestedBall T h P d f x ε := by
  letI hμ (i : C) : IsProbabilityMeasure (P.μ i) := P.prob _
  letI hv := frozen_prob T P x
  let a := G.x T h
  let b := G.y T h
  let c := G.z T h
  let K := {z | G.fullEquation d z ∈ ball 0 ε}
  have hm : MeasurableSet K := measurableSet_ball.preimage (G.fullEquation_continuous d).measurable
  have hi := hf.integrableOn_compact (μ:=frozenLaw T P x) (isCompact_univ_pi P.compact)
  rw [IntegrableOn,Measure.restrict_eq_self_of_ae_mem (frozen_ae T P x hx)] at hi
  let q : (C → Vec F) → ℂ := fun z => series d * Complex.ofReal (K.indicator f z)
  have hq : Integrable q (frozenLaw T P x) := (hi.indicator hm).ofReal.const_mul _
  have hs := G.conditional_preserving T h P x
  have hs' := hs.integrable_comp_of_integrable hq
  have hsix := JointDelta.six (Measure.pi fun j => P.μ (a.tail j))
    (Measure.pi fun j => P.μ (b.tail j)) (Measure.pi fun j => P.μ (c.tail j))
    (P.μ a.head) (P.μ b.head) (P.μ c.head) hs'
  have he : G.fullBall d f (frozenLaw T P x) ε =
      ((volume.real (ball (0:E F) ε))⁻¹ • (∫ z, q z ∂frozenLaw T P x)).re := by
    unfold q fullBall
    rw [integral_const_mul,integral_complex_ofReal,integral_indicator hm,
      Complex.smul_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
    unfold K
    rw [smul_eq_mul]
    ring
  rw [he,nestedBall]
  apply congrArg Complex.re
  apply congrArg (_ • ·)
  rw [← hs.map_eq] at hq ⊢
  refine (integral_map hs.measurable.aemeasurable hq.aestronglyMeasurable).trans (hsix.trans ?_)
  have heq (p : G.Params T F) (t : Vec F) :
      q (G.paste T h x (JointDelta.tuple p t)) = G.marked T h d f ε (x,p) t := by
    simp only [q,K,Set.indicator,Set.mem_setOf_eq,fullEquation_paste,marked]
    split_ifs <;> simp
  simp only [Function.comp_apply,JointDelta.assemble,heq,a,b,c]

include hP hf in
theorem frozenBall_limit (x : C → Vec F) (hx : x ∈ Set.univ.pi P.Z) :
    Tendsto (G.fullBall d f (frozenLaw T P x)) (𝓝[>] (0:ℝ))
      (𝓝 (G.density T h P d f x)) :=
  (G.nestedBall_limit T h P d f hP hf x hx).congr' (Eventually.of_forall fun ε =>
    (G.fullBall_eq T h P d f hf x hx ε).symm)

end DirectLabels.Groups
#print axioms DirectLabels.Groups.nestedBall_limit
#print axioms DirectLabels.Groups.fullBall_eq
#print axioms DirectLabels.Groups.frozenBall_limit
