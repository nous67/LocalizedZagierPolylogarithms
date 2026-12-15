import DirectDensityContinuous
import DeltaProduct

/-!
# Moving the target of a signed equation on unpaired labels

The frozen coordinates vary on the full compact domain. Solving for
the third head at output y gives a jointly continuous weighted density
whose value at y = 0 is the kernel used in the arithmetic comparison.
-/
noncomputable section
open Finset Filter NumberField WeightFive.FourierCount GlobalSieve MeasureTheory Metric
open NumberField.mixedEmbedding (mixedSpace normAtPlace)
open MainData HeadGeometry JointPhysical
open scoped Classical Topology
namespace DirectLabels.Groups
set_option maxHeartbeats 3500000
set_option synthInstance.maxHeartbeats 200000

variable {C : Type} [Fintype C] {r : ℕ} (G : Groups C r) (T : Finset C) (h : T.card < r)
    {F : Type} [Field F] [NumberField F] (P : Family (Axis F) C)
    (d : Coeff F) (f : (C → Vec F) → ℝ)
    (hP : ∀ i : C, ∀ x ∈ P.Z i, ∀ v, normAtPlace v (TileApprox.chart F x) ≠ 0)

abbrev Param (F : Type) [Field F] [NumberField F] := (C → Vec F) × G.Params T F

def firstTwo (p : G.Param T F) : E F :=
  action (fixed (G.a ∩ T) d.a p.1 * ∏ i, TileApprox.chart F (p.2.1 i))
    (WithLp.toLp 2 p.2.2.2.2.1) +
  action (fixed (G.b ∩ T) d.b p.1 * ∏ i, TileApprox.chart F (p.2.2.1 i))
    (WithLp.toLp 2 p.2.2.2.2.2)

def shifted (y : E F) (p : G.Param T F) : Vec F :=
  WithLp.ofLp (action (reciprocal (G.third T d p.1 p.2)) (y - G.firstTwo T d p))

def shiftedDensity (y : E F) (p : G.Param T F) : ℂ :=
  (|(action (G.third T d p.1 p.2)).det|⁻¹ : ℝ) *
    ((P.ρ (G.z T h).head (G.shifted T d y p) : ℂ) * (series d *
      (f (G.paste T h p.1 (JointDelta.tuple p.2 (G.shifted T d y p))) : ℂ)))

theorem shifted_zero (p : G.Param T F) :
    G.shiftedDensity T h P d f 0 p = G.densityAt T h P d f p.1 p.2 := by
  simp only [shiftedDensity,shifted,firstTwo,zero_sub,densityAt,solved,mul_assoc]

theorem firstTwo_cont : Continuous (G.firstTwo T d) := by
  have h₁ : Continuous (fun p : G.Param T F =>
      fixed (G.a ∩ T) d.a p.1 * ∏ i, TileApprox.chart F (p.2.1 i)) := by
    unfold fixed
    fun_prop
  have h₂ : Continuous (fun p : G.Param T F =>
      fixed (G.b ∩ T) d.b p.1 * ∏ i, TileApprox.chart F (p.2.2.1 i)) := by
    unfold fixed
    fun_prop
  have h₄ : Continuous (fun p : G.Param T F => WithLp.toLp 2 p.2.2.2.2.1) :=
    (PiLp.continuous_toLp 2 (fun _ => ℝ)).comp (by fun_prop)
  have h₅ : Continuous (fun p : G.Param T F => WithLp.toLp 2 p.2.2.2.2.2) :=
    (PiLp.continuous_toLp 2 (fun _ => ℝ)).comp (by fun_prop)
  exact (((continuous_action F).comp h₁).clm_apply h₄).add
    (((continuous_action F).comp h₂).clm_apply h₅)

include hP
theorem shifted_cont :
    ContinuousOn (Function.uncurry (G.shifted T d)) (Set.univ ×ˢ G.region T h P) := by
  let M := Function.uncurry (G.third T d)
  have hn : ∀ a ∈ M '' G.region T h P, ∀ ν, normAtPlace ν a ≠ 0 := by
    rintro _ ⟨p,hp,rfl⟩
    exact G.third_valid T h P d hP p hp
  have hi := (continuousOn_reciprocal hn).comp (G.third_cont T d).continuousOn
    (fun _ hp => Set.mem_image_of_mem _ hp)
  have hr : ContinuousOn (fun z : E F × G.Param T F => reciprocal (M z.2))
      (Set.univ ×ˢ G.region T h P) :=
    hi.comp continuous_snd.continuousOn fun _ hp => hp.2
  exact (PiLp.continuous_ofLp 2 (fun _ => ℝ)).comp_continuousOn
    (((continuous_action F).comp_continuousOn hr).clm_apply
      (continuous_fst.sub ((G.firstTwo_cont T d).comp continuous_snd)).continuousOn)

theorem shiftedDensity_cont (hf : Continuous f) :
    ContinuousOn (Function.uncurry (G.shiftedDensity T h P d f)) (Set.univ ×ˢ G.region T h P) := by
  have hs := G.shifted_cont T h P d hP
  have hd := ContinuousLinearMap.continuous_det.comp ((continuous_action F).comp (G.third_cont T d))
  have hi := (hd.comp (continuous_snd (X:=E F))).abs.continuousOn.inv₀
    (s := Set.univ ×ˢ G.region T h P) (fun p hp => abs_ne_zero.mpr
      (JointDelta.det_ne _ (G.third_valid T h P d hP p.2 hp.2)))
  have hc := (hf.comp (G.paste_cont T h)).comp_continuousOn
    ((continuous_fst.comp continuous_snd).continuousOn.prodMk
      ((continuous_snd.comp continuous_snd).continuousOn.prodMk hs))
  have hm := (P.lip (G.z T h).head).continuous.comp_continuousOn hs
  exact (Complex.continuous_ofReal.comp_continuousOn hi).mul
    ((Complex.continuous_ofReal.comp_continuousOn hm).mul
      (continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn hc)))

theorem shiftedDensity_continuous (hf : ContinuousOn f (Set.univ.pi P.Z)) :
    ContinuousOn (Function.uncurry (G.shiftedDensity T h P d f)) (Set.univ ×ˢ G.region T h P) := by
  let K := Set.univ.pi P.Z
  have hK : IsCompact K := isCompact_univ_pi fun i => P.compact i
  let φ : C(K,ℝ) := ⟨fun p => f p,continuousOn_iff_continuous_restrict.mp hf⟩
  obtain ⟨g,_,he⟩ := φ.exists_restrict_eq_forall_mem_of_closed
    (fun _ => Set.mem_univ _) Set.univ_nonempty hK.isClosed
  have he' : ∀ a ∈ K, f a = g a := fun a ha => (DFunLike.congr_fun he ⟨a,ha⟩).symm
  refine (G.shiftedDensity_cont T h P d g hP g.continuous).congr ?_
  rintro ⟨y,p⟩ hp
  simp only [Function.uncurry,shiftedDensity]
  by_cases ht : G.shifted T d y p ∈ P.Z (G.z T h).head
  · have hm := JointDelta.tuple_mem P (G.x T h) (G.y T h) (G.z T h) p.2 _ hp.2.2 ht
    rw [he' _ (G.paste_support T h P p.1 hp.2.1 _ hm)]
  · simp only [P.off _ _ ht,Complex.ofReal_zero,zero_mul]

omit hP in
def marked (ε : ℝ) (p : G.Param T F) (t : Vec F) : ℂ :=
  if G.firstTwo T d p + action (G.third T d p.1 p.2) (WithLp.toLp 2 t) ∈ ball 0 ε then
    series d * (f (G.paste T h p.1 (JointDelta.tuple p.2 t)) : ℂ)
  else 0

theorem head_eq (ε : ℝ) (p : G.Param T F) (hp : p ∈ G.region T h P) :
    (∫ t, G.marked T h d f ε p t ∂P.μ (G.z T h).head) =
      ∫ y in ball (0 : E F) ε, G.shiftedDensity T h P d f y p :=
  JointDelta.affine P _ (G.third T d p.1 p.2) (G.third_valid T h P d hP p hp)
    (G.firstTwo T d p) (fun t => series d * (f (G.paste T h p.1 (JointDelta.tuple p.2 t)) : ℂ))
    _ measurableSet_ball

end DirectLabels.Groups
#print axioms DirectLabels.Groups.shifted_zero
#print axioms DirectLabels.Groups.shiftedDensity_continuous
#print axioms DirectLabels.Groups.head_eq
