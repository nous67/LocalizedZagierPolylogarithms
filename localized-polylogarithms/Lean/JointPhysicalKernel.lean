import MainMass
import PairedOne
import JointCube

/-!
# Kernel for one joint test after eliminating the third head

The tails and the first two heads keep their original probability laws.
Only the third head contributes a density and a reciprocal determinant.
-/

noncomputable section
open NumberField Finset Filter MeasureTheory WeightFive.FourierCount
open NumberField.mixedEmbedding (mixedSpace normAtPlace)
open scoped Classical ComplexOrder
namespace JointPhysical
open GlobalSieve MainData CenterFamily HeadGeometry PairedOne
set_option maxHeartbeats 3400000
set_option synthInstance.maxHeartbeats 250000

variable {F : Type} [Field F] [NumberField F] {C : Type*}
  (P : Family (Axis F) C) {k l m : ℕ}

abbrev Vec (F : Type) [Field F] [NumberField F] := Axis F → ℝ
abbrev Tail (F : Type) [Field F] [NumberField F] (n : ℕ) := Fin n → Vec F
abbrev Point (F : Type) [Field F] [NumberField F] (k l m : ℕ) :=
  Tail F k × Tail F l × Tail F m × Vec F × Vec F

structure Data (F : Type) [Field F] [NumberField F] where
  H : ℝ
  s : ℕ
  t : ℕ
  r : ℕ
  a : 𝓞 F
  b : 𝓞 F
  c : 𝓞 F

def support (x : Labels C k) : Set (Tail F k) :=
  Set.univ.pi fun i => P.Z (x.tail i)

theorem compact (x : Labels C k) : IsCompact (support P x) :=
  isCompact_univ_pi fun _ => P.compact _

theorem tail_ae (x : Labels C k) :
    ∀ᵐ u ∂Measure.pi (fun i => P.μ (x.tail i)), u ∈ support P x := by
  letI hμ (i : C) : IsProbabilityMeasure (P.μ i) := P.prob _
  simp only [support,Set.mem_univ_pi,ae_all_iff]
  exact fun j => (Measure.quasiMeasurePreserving_eval (fun r => P.μ (x.tail r)) j).ae
    (GridIntegral.ae_support P _)

def domain (x : Labels C k) (y : Labels C l) (z : Labels C m) : Set (Point F k l m) :=
  support P x ×ˢ support P y ×ˢ support P z ×ˢ P.Z x.head ×ˢ P.Z y.head

variable (q : Data F)

def Valid (z : Labels C m) : Prop :=
  ∀ w ∈ support P z, ∀ ν, normAtPlace ν (SliceValue.multiplier q.H q.r q.c w) ≠ 0

theorem valid (z : Labels C m)
    (h : ∀ i : C, ∀ y ∈ P.Z i, ∀ ν, normAtPlace ν (TileApprox.chart F y) ≠ 0)
    (hH : 0 < q.H) (hc : q.c ≠ 0) : Valid P q z := by
  intro w hw ν
  rw [SliceValue.multiplier,map_mul,map_prod,RealShift.coeff,mixedEmbedding.normAtPlace_smul]
  refine mul_ne_zero (mul_ne_zero (by positivity) ?_) (prod_ne_zero_iff.mpr fun i _ =>
    h _ _ (Set.mem_univ_pi.mp hw i) _)
  rw [RealShift.embed,mixedEmbedding.normAtPlace_apply,← InfinitePlace.norm_embedding_eq]
  exact norm_ne_zero_iff.mpr ((map_ne_zero ν.embedding).mpr (RingOfIntegers.coe_ne_zero_iff.mpr hc))

def last (p : Point F k l m) : E F :=
  action (reciprocal (SliceValue.multiplier q.H q.r q.c p.2.2.1))
    (-(action (SliceValue.multiplier q.H q.s q.a p.1) (WithLp.toLp 2 p.2.2.2.1) +
       action (SliceValue.multiplier q.H q.t q.b p.2.1) (WithLp.toLp 2 p.2.2.2.2)))

def weight (d : Coeff F) (z : Labels C m) (p : Point F k l m) : ℂ :=
  (|(action (SliceValue.multiplier q.H q.r q.c p.2.2.1)).det|⁻¹ : ℝ) *
    (P.ρ z.head (WithLp.ofLp (last q p)) : ℂ) * series d

def inputs (p : Point F k l m) : JointCube.Box (Axis F) k l m :=
  JointCube.encode P.R (fun i => i.elim p.2.2.2.1 p.1)
    (fun i => i.elim p.2.2.2.2 p.2.1)
    (fun i => i.elim (WithLp.ofLp (last q p)) p.2.2.1)

theorem nonneg (d : Coeff F) (z : Labels C m) (p : Point F k l m) :
    0 ≤ weight P q d z p :=
  mul_nonneg (mul_nonneg (Complex.zero_le_real.mpr (inv_nonneg.mpr (abs_nonneg _)))
    (Complex.zero_le_real.mpr (WeightedDensity.nonneg _ _ _))) (MainMass.series_pos d).le

private theorem det_ne {a : mixedSpace F} (h : ∀ ν, normAtPlace ν a ≠ 0) :
    (action a).det ≠ 0 := by
  let b : E F ≃ₗ[ℝ] E F := {
    (action a).toLinearMap with
    invFun := action (reciprocal a)
    left_inv := by
      intro x
      change action (reciprocal a) (action a x) = x
      rw [action_apply,action_apply,ContinuousLinearEquiv.apply_symm_apply,← mul_assoc,
        reciprocal_mul h,one_mul,ContinuousLinearEquiv.symm_apply_apply]
    right_inv := by
      intro x
      change action a (action (reciprocal a) x) = x
      rw [action_apply,action_apply,ContinuousLinearEquiv.apply_symm_apply,← mul_assoc,
        mul_comm a _,reciprocal_mul h,one_mul,ContinuousLinearEquiv.symm_apply_apply] }
  exact (LinearEquiv.isUnit_det' b).ne_zero

private theorem mult_cont (H : ℝ) (s : ℕ) (a : 𝓞 F) :
    Continuous (SliceValue.multiplier (k := k) H s a) := by
  unfold SliceValue.multiplier
  fun_prop

variable (x : Labels C k) (y : Labels C l) (z : Labels C m) (h : Valid P q z)
include h

theorem last_cont : ContinuousOn (last q) (domain P x y z) := by
  have h₁ := (continuous_action F).comp ((mult_cont (k:=k) q.H q.s q.a).comp
    (continuous_fst : Continuous (@Prod.fst (Tail F k) (Tail F l × Tail F m × Vec F × Vec F))))
  have h₂ := (continuous_action F).comp ((mult_cont (k:=l) q.H q.t q.b).comp
    (show Continuous (fun p : Point F k l m => p.2.1) by fun_prop))
  have h₃ : ContinuousOn (fun p : Point F k l m =>
      reciprocal (SliceValue.multiplier q.H q.r q.c p.2.2.1)) (domain P x y z) := by
    let M := SliceValue.multiplier (k:=m) q.H q.r q.c
    have hn : ∀ a ∈ M '' support P z, ∀ ν, normAtPlace ν a ≠ 0 := by
      rintro _ ⟨w,hw,rfl⟩
      exact h w hw
    apply (continuousOn_reciprocal hn).comp
      ((mult_cont (k:=m) q.H q.r q.c).comp
        (show Continuous (fun p : Point F k l m => p.2.2.1) by fun_prop)).continuousOn
    exact fun p hp => ⟨_,hp.2.2.1,rfl⟩
  have h₄ : Continuous (fun p : Point F k l m => WithLp.toLp 2 p.2.2.2.1) :=
    (PiLp.continuous_toLp 2 (fun _ => ℝ)).comp (by fun_prop)
  have h₅ : Continuous (fun p : Point F k l m => WithLp.toLp 2 p.2.2.2.2) :=
    (PiLp.continuous_toLp 2 (fun _ => ℝ)).comp (by fun_prop)
  exact ((continuous_action F).comp_continuousOn h₃).clm_apply
    (((h₁.clm_apply h₄).add (h₂.clm_apply h₅)).neg.continuousOn)

theorem weight_cont (d : Coeff F) :
    ContinuousOn (weight P q d z) (domain P x y z) := by
  have hd := ContinuousLinearMap.continuous_det.comp ((continuous_action F).comp
    ((mult_cont (k:=m) q.H q.r q.c).comp
      (show Continuous (fun p : Point F k l m => p.2.2.1) by fun_prop)))
  have hi := hd.abs.continuousOn.inv₀ (s := domain P x y z)
    (fun p hp => abs_ne_zero.mpr (det_ne (h _ hp.2.2.1)))
  have hc := (PiLp.continuous_ofLp 2 (fun _ => ℝ)).comp_continuousOn (last_cont P q x y z h)
  exact ((Complex.continuous_ofReal.comp_continuousOn hi).mul
    (Complex.continuous_ofReal.comp_continuousOn ((P.lip z.head).continuous.comp_continuousOn hc))).mul
      continuousOn_const

theorem inputs_cont : ContinuousOn (inputs P q) (domain P x y z) := by
  have h₁ : Continuous (fun p : Point F k l m => fun i : Option (Fin k) => i.elim p.2.2.2.1 p.1) := by
    apply continuous_pi
    rintro (_|j) <;> simp <;> fun_prop
  have h₂ : Continuous (fun p : Point F k l m => fun i : Option (Fin l) => i.elim p.2.2.2.2 p.2.1) := by
    apply continuous_pi
    rintro (_|j) <;> simp <;> fun_prop
  have h₃ : ContinuousOn (fun p : Point F k l m => fun i : Option (Fin m) =>
      i.elim (WithLp.ofLp (last q p)) p.2.2.1) (domain P x y z) := by
    apply continuousOn_pi.mpr
    rintro (_|j)
    · exact (PiLp.continuous_ofLp 2 (fun _ => ℝ)).comp_continuousOn (last_cont P q x y z h)
    · exact (show Continuous (fun p : Point F k l m => p.2.2.1 j) by fun_prop).continuousOn
  exact (JointCube.continuous_encode (Axis F) k l m P.R).comp_continuousOn
    (h₁.continuousOn.prodMk (h₂.continuousOn.prodMk h₃))

end JointPhysical
#print axioms JointPhysical.valid
#print axioms JointPhysical.nonneg
#print axioms JointPhysical.last_cont
#print axioms JointPhysical.weight_cont
#print axioms JointPhysical.inputs_cont
