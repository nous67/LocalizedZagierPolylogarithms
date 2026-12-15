import DirectDensity

/-!
# Continuity in prescribed coordinates before integration
-/
noncomputable section
open Finset PairedOne NumberField WeightFive.FourierCount MeasureTheory
open NumberField.mixedEmbedding (mixedSpace normAtPlace)
open GlobalSieve MainData CenterFamily HeadGeometry JointPhysical
open scoped Classical
namespace DirectLabels.Groups
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 160000

variable {C : Type} [Fintype C] {r : ℕ} (G : Groups C r) (T : Finset C)
    (h : T.card < r)
    {F : Type} [Field F] [NumberField F] (P : Family (Axis F) C)
    (d : Coeff F) (f : (C → Axis F → ℝ) → ℝ)
    (hP : ∀ i : C, ∀ y ∈ P.Z i, ∀ ν, normAtPlace ν (TileApprox.chart F y) ≠ 0)

def region : Set ((C → Vec F) × G.Params T F) :=
  (Set.univ.pi P.Z) ×ˢ domain P (G.x T h) (G.y T h) (G.z T h)

theorem third_cont : Continuous (Function.uncurry (G.third T d)) := by
  unfold Function.uncurry third fixed
  fun_prop

include hP in
theorem third_valid (p : (C → Vec F) × G.Params T F) (hp : p ∈ G.region T h P) (ν : InfinitePlace F) :
    normAtPlace ν (G.third T d p.1 p.2) ≠ 0 := by
  rw [third,fixed,map_mul,map_mul,map_prod,map_prod]
  refine mul_ne_zero (mul_ne_zero ?_ (prod_ne_zero_iff.mpr fun i _ =>
    hP _ _ (Set.mem_univ_pi.mp hp.1 i) _)) (prod_ne_zero_iff.mpr fun i _ =>
      hP _ _ (Set.mem_univ_pi.mp hp.2.2.2.1 i) _)
  rw [RealShift.embed,mixedEmbedding.normAtPlace_apply,← InfinitePlace.norm_embedding_eq]
  exact norm_ne_zero_iff.mpr ((map_ne_zero ν.embedding).mpr
    (RingOfIntegers.coe_ne_zero_iff.mpr (right_ne_zero_of_mul d.ne)))

include hP in
theorem solved_cont : ContinuousOn (Function.uncurry (G.solved T d)) (G.region T h P) := by
  let M := Function.uncurry (G.third T d)
  have hn : ∀ a ∈ M '' G.region T h P, ∀ ν, normAtPlace ν a ≠ 0 := by
    rintro _ ⟨p,hp,rfl⟩
    exact G.third_valid T h P d hP p hp
  have hi := (continuousOn_reciprocal hn).comp (G.third_cont T d).continuousOn
    (fun _ hp => Set.mem_image_of_mem _ hp)
  have h₁ : Continuous (fun p : (C → Vec F) × G.Params T F =>
      fixed (G.a ∩ T) d.a p.1 * ∏ i, TileApprox.chart F (p.2.1 i)) := by
    unfold fixed
    fun_prop
  have h₂ : Continuous (fun p : (C → Vec F) × G.Params T F =>
      fixed (G.b ∩ T) d.b p.1 * ∏ i, TileApprox.chart F (p.2.2.1 i)) := by
    unfold fixed
    fun_prop
  have h₄ : Continuous (fun p : (C → Vec F) × G.Params T F => WithLp.toLp 2 p.2.2.2.2.1) :=
    (PiLp.continuous_toLp 2 (fun _ => ℝ)).comp (by fun_prop)
  have h₅ : Continuous (fun p : (C → Vec F) × G.Params T F => WithLp.toLp 2 p.2.2.2.2.2) :=
    (PiLp.continuous_toLp 2 (fun _ => ℝ)).comp (by fun_prop)
  have hc := ((continuous_action F).comp h₁).clm_apply h₄
  have hd := ((continuous_action F).comp h₂).clm_apply h₅
  exact (PiLp.continuous_ofLp 2 (fun _ => ℝ)).comp_continuousOn
    (((continuous_action F).comp_continuousOn hi).clm_apply (hc.add hd).neg.continuousOn)

theorem paste_cont : Continuous (fun p : (C → Vec F) × G.Params T F × Vec F =>
    G.paste T h p.1 (JointDelta.tuple p.2.1 p.2.2)) := by
  apply continuous_pi
  intro i
  obtain ⟨j,rfl⟩ := G.onto T h i
  simp only [paste_at]
  rcases j with j|j|j|j
  · simp only [Sum.elim_inl]
    fun_prop
  all_goals cases j <;> simp [JointDelta.tuple] <;> fun_prop

include hP in
theorem densityAt_cont (hf : Continuous f) :
    ContinuousOn (Function.uncurry (G.densityAt T h P d f)) (G.region T h P) := by
  have hs := G.solved_cont T h P d hP
  have hd := ContinuousLinearMap.continuous_det.comp ((continuous_action F).comp (G.third_cont T d))
  have hi := hd.abs.continuousOn.inv₀ (s := G.region T h P)
    (fun p hp => abs_ne_zero.mpr (JointDelta.det_ne _ (G.third_valid T h P d hP p hp)))
  have hc := (hf.comp (G.paste_cont T h)).comp_continuousOn
    (continuous_fst.continuousOn.prodMk (continuous_snd.continuousOn.prodMk hs))
  have hm := (P.lip (G.z T h).head).continuous.comp_continuousOn hs
  exact (((Complex.continuous_ofReal.comp_continuousOn hi).mul
    (Complex.continuous_ofReal.comp_continuousOn hm)).mul continuousOn_const).mul
      (Complex.continuous_ofReal.comp_continuousOn hc)

end DirectLabels.Groups
#print axioms DirectLabels.Groups.densityAt_cont
