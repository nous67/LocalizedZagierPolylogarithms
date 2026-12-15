import DirectRatioDeltaJoin

/-!
# Projection of the conditional signed density

Averaging the finer density over the product law keeping S fixed gives
the coarser density at S for every supported point. There is no choice
of almost-everywhere representatives.
-/
noncomputable section
open Finset Filter NumberField WeightFive.FourierCount GlobalSieve MeasureTheory Metric
open NumberField.mixedEmbedding (normAtPlace)
open MainData HeadGeometry JointPhysical
open scoped Classical Topology
namespace DirectLabels.Groups
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000

variable {C : Type} [Fintype C] {r : ℕ} (G : Groups C r) (T : Finset C) (h : T.card < r)
    {F : Type} [Field F] [NumberField F] (P : Family (Axis F) C)
    (d : Coeff F) (f : (C → Vec F) → ℝ)
    (hP : ∀ i : C, ∀ x ∈ P.Z i, ∀ v, normAtPlace v (TileApprox.chart F x) ≠ 0)
    (hf : ContinuousOn f (Set.univ.pi P.Z))
    (S : Finset C) (hST : S ⊆ T) (x : C → Vec F) (hx : x ∈ Set.univ.pi P.Z)

include hf hST hx
theorem fullBall_integrated (ε : ℝ) :
    G.fullBall d f (frozenLaw S P x) ε = G.integratedBall T h P d f (frozenLaw S P x) ε := by
  letI hμ (i : C) : IsProbabilityMeasure (P.μ i) := P.prob _
  letI hv := frozen_prob S P x
  letI hw := G.five_prob T h P
  let K := {z | G.fullEquation d z ∈ ball 0 ε}
  have hm : MeasurableSet K := measurableSet_ball.preimage (G.fullEquation_continuous d).measurable
  have hi := hf.integrableOn_compact (μ:=frozenLaw S P x) (isCompact_univ_pi P.compact)
  rw [IntegrableOn,Measure.restrict_eq_self_of_ae_mem (frozen_ae S P x hx)] at hi
  let q : (C → Vec F) → ℂ := fun z => series d * Complex.ofReal (K.indicator f z)
  have hq : Integrable q (frozenLaw S P x) := (hi.indicator hm).ofReal.const_mul _
  have hs := G.refresh_preserving T h P S hST x
  have hs' := hs.integrable_comp_of_integrable hq
  have he : G.fullBall d f (frozenLaw S P x) ε =
      ((volume.real (ball (0:E F) ε))⁻¹ • (∫ z, q z ∂frozenLaw S P x)).re := by
    unfold q fullBall
    rw [integral_const_mul,integral_complex_ofReal,integral_indicator hm,
      Complex.smul_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero,smul_eq_mul]
    unfold K
    ring
  rw [he,integratedBall]
  apply congrArg Complex.re
  apply congrArg (_ • ·)
  rw [← hs.map_eq] at hq
  conv_lhs => rw [← hs.map_eq]
  refine (integral_map hs.measurable.aemeasurable hq.aestronglyMeasurable).trans
    ((integral_prod _ hs').trans ?_)
  have heq (p : G.Param T F) (t : Vec F) :
      q (G.paste T h p.1 (JointDelta.tuple p.2 t)) = G.marked T h d f ε p t := by
    simp only [q,K,Set.indicator,Set.mem_setOf_eq,fullEquation_paste,marked]
    split_ifs <;> simp
  simp only [Function.comp_apply,heq]

include hP in
theorem density_tower :
    (∫ z, G.density T h P d f z ∂frozenLaw S P x) =
      G.density S ((card_le_card hST).trans_lt h) P d f x := by
  letI hv := frozen_prob S P x
  have hl := G.integratedBall_limit T h P d f hP hf (frozenLaw S P x) (frozen_ae S P x hx)
  have hr := G.frozenBall_limit S ((card_le_card hST).trans_lt h) P d f hP hf x hx
  exact tendsto_nhds_unique hl (hr.congr' (Eventually.of_forall
    (G.fullBall_integrated T h P d f hf S hST x hx)))

end DirectLabels.Groups
#print axioms DirectLabels.Groups.fullBall_integrated
#print axioms DirectLabels.Groups.density_tower
