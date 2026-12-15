import JointDeltaAffine

/-!
# Joint continuity of the output density before averaging over the tails

For each choice of the three tails and the first two heads, the solved
head varies continuously with the prescribed output. At output zero this
is exactly the integrand in the physical formula of the counting theorem.
-/
noncomputable section
open NumberField Finset Filter MeasureTheory WeightFive.FourierCount
open NumberField.mixedEmbedding (mixedSpace normAtPlace)
open scoped Classical Topology
namespace JointDelta
open GlobalSieve MainData CenterFamily HeadGeometry PairedOne JointPhysical
set_option maxHeartbeats 3600000
set_option synthInstance.maxHeartbeats 250000

variable {F : Type} [Field F] [NumberField F] {C : Type*}
  (P : Family (Axis F) C) {k l m : ℕ}

variable (q : Data F)

def part (p : Point F k l m) : E F :=
  action (SliceValue.multiplier q.H q.s q.a p.1) (WithLp.toLp 2 p.2.2.2.1) +
  action (SliceValue.multiplier q.H q.t q.b p.2.1) (WithLp.toLp 2 p.2.2.2.2)

def third (w : Tail F m) := SliceValue.multiplier q.H q.r q.c w

def root (v : E F) (p : Point F k l m) : Vec F :=
  WithLp.ofLp (action (reciprocal (third q p.2.2.1)) (v - part q p))

def tuple (p : Point F k l m) (u : Vec F) : JointPullback.Space (Axis F) k l m :=
  (fun i => i.elim p.2.2.2.1 p.1,
   fun i => i.elim p.2.2.2.2 p.2.1,
   fun i => i.elim u p.2.2.1)

def density (d : Coeff F) (z : Labels C m) (f : JointPullback.Space (Axis F) k l m → ℝ)
    (v : E F) (p : Point F k l m) : ℂ :=
  (|(action (third q p.2.2.1)).det|⁻¹ : ℝ) *
    ((P.ρ z.head (root q v p) : ℂ) * (series d * (f (tuple p (root q v p)) : ℂ)))

theorem density_zero (d : Coeff F) (z : Labels C m) (f : JointPullback.Space (Axis F) k l m → ℝ)
    (p : Point F k l m) : density P q d z f 0 p =
    weight P q d z p * (f (JointContinuous.args q p) : ℂ) := by
  simp only [density, root, zero_sub, weight, JointContinuous.args, last, third, part,
    tuple, mul_assoc]

private theorem mult_cont (H : ℝ) (s : ℕ) (a : 𝓞 F) :
    Continuous (SliceValue.multiplier (k := k) H s a) := by
  unfold SliceValue.multiplier
  fun_prop

theorem part_cont : Continuous (part (k:=k) (l:=l) (m:=m) q) := by
  have h₁ := (continuous_action F).comp ((mult_cont (k:=k) q.H q.s q.a).comp
    (show Continuous (fun p : Point F k l m => p.1) by fun_prop))
  have h₂ := (continuous_action F).comp ((mult_cont (k:=l) q.H q.t q.b).comp
    (show Continuous (fun p : Point F k l m => p.2.1) by fun_prop))
  have h₄ : Continuous (fun p : Point F k l m => WithLp.toLp 2 p.2.2.2.1) :=
    (PiLp.continuous_toLp 2 (fun _ => ℝ)).comp (by fun_prop)
  have h₅ : Continuous (fun p : Point F k l m => WithLp.toLp 2 p.2.2.2.2) :=
    (PiLp.continuous_toLp 2 (fun _ => ℝ)).comp (by fun_prop)
  exact (h₁.clm_apply h₄).add (h₂.clm_apply h₅)

variable (x : Labels C k) (y : Labels C l) (z : Labels C m) (h : Valid P q z)
include h
theorem root_cont :
    ContinuousOn (Function.uncurry (root q)) (Set.univ ×ˢ domain P x y z) := by
  let M := third (m:=m) q
  have hn : ∀ a ∈ M '' support P z, ∀ ν, normAtPlace ν a ≠ 0 := by
    rintro _ ⟨w,hw,rfl⟩
    exact h w hw
  have hr : ContinuousOn (fun p : E F × Point F k l m =>
      reciprocal (M p.2.2.2.1)) (Set.univ ×ˢ domain P x y z) := by
    apply (continuousOn_reciprocal hn).comp
      ((mult_cont (k:=m) q.H q.r q.c).comp
        (show Continuous (fun p : E F × Point F k l m => p.2.2.2.1) by fun_prop)).continuousOn
    exact fun p hp => ⟨_,hp.2.2.2.1,rfl⟩
  have hp := (part_cont (k:=k) (l:=l) (m:=m) q).comp
    (show Continuous (fun p : E F × Point F k l m => p.2) by fun_prop)
  exact (PiLp.continuous_ofLp 2 (fun _ => ℝ)).comp_continuousOn
    (((continuous_action F).comp_continuousOn hr).clm_apply
      (continuous_fst.sub hp).continuousOn)

theorem density_cont (d : Coeff F) (f : JointPullback.Space (Axis F) k l m → ℝ)
    (hf : Continuous f) :
    ContinuousOn (Function.uncurry (density P q d z f)) (Set.univ ×ˢ domain P x y z) := by
  have hr := root_cont P q x y z h
  have hd := ContinuousLinearMap.continuous_det.comp ((continuous_action F).comp
    ((mult_cont (k:=m) q.H q.r q.c).comp
      (show Continuous (fun p : E F × Point F k l m => p.2.2.2.1) by fun_prop)))
  have hi := hd.abs.continuousOn.inv₀ (s := Set.univ ×ˢ domain P x y z)
    (fun p hp => abs_ne_zero.mpr (det_ne _ (h _ hp.2.2.2.1)))
  have ht : Continuous (fun p : Point F k l m × Vec F => tuple p.1 p.2) := by
    apply Continuous.prodMk
    · apply continuous_pi
      rintro (_|i) <;> simp <;> fun_prop
    apply Continuous.prodMk <;> apply continuous_pi <;> rintro (_|i) <;>
      simp <;> fun_prop
  have hu := (hf.comp ht).comp_continuousOn (continuous_snd.continuousOn.prodMk hr)
  exact (Complex.continuous_ofReal.comp_continuousOn hi).mul
    ((Complex.continuous_ofReal.comp_continuousOn
      ((P.lip z.head).continuous.comp_continuousOn hr)).mul
        (continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn hu)))

end JointDelta
#print axioms JointDelta.density_zero
#print axioms JointDelta.part_cont
#print axioms JointDelta.root_cont
#print axioms JointDelta.density_cont
