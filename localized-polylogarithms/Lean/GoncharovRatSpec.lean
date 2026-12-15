import GoncharovSpecNormalize

/-!
# Finite places of the rational function field

For every field F and a : F, the functions with no pole at a form a
valuation subring of F(t). Evaluation on reduced fractions induces a
surjective residue map which fixes constants and takes t to a.
-/
noncomputable section
open scoped Polynomial Classical
namespace GoncharovCut.Presentation.Spec
set_option maxHeartbeats 2400000

variable {F : Type*} [Field F] (a : F)

def Regular (f : RatFunc F) : Prop := Polynomial.eval₂ (RingHom.id F) a f.denom ≠ 0

private theorem reg_of_dvd {f : RatFunc F} {q : F[X]}
    (h : f.denom ∣ q) (hq : Polynomial.eval₂ (RingHom.id F) a q ≠ 0) : Regular a f :=
  fun he => hq (Polynomial.eval₂_eq_zero_of_dvd_of_eval₂_eq_zero _ _ h he)

private theorem reg_add {f g : RatFunc F} (hf : Regular a f) (hg : Regular a g) :
    Regular a (f+g) := by
  apply reg_of_dvd a (RatFunc.denom_add_dvd f g)
  rw [Polynomial.eval₂_mul]
  exact mul_ne_zero hf hg

private theorem reg_mul {f g : RatFunc F} (hf : Regular a f) (hg : Regular a g) :
    Regular a (f*g) := by
  apply reg_of_dvd a (RatFunc.denom_mul_dvd f g)
  rw [Polynomial.eval₂_mul]
  exact mul_ne_zero hf hg

theorem regular_inv (f : RatFunc F)
    (h : Polynomial.eval₂ (RingHom.id F) a f.num ≠ 0) : Regular a f⁻¹ := by
  have hd := RatFunc.denom_div_dvd f.denom f.num
  rw [← inv_div, RatFunc.num_div_denom] at hd
  exact reg_of_dvd a hd h

theorem regular_or_inv (f : RatFunc F) : Regular a f ∨ Regular a f⁻¹ := by
  by_cases h : Regular a f
  · exact Or.inl h
  right
  apply regular_inv
  intro hz
  obtain ⟨p,q,hpq⟩ := RatFunc.isCoprime_num_denom f
  have he := congrArg (Polynomial.eval₂ (RingHom.id F) a) hpq
  have hd := not_ne_iff.mp h
  simp only [Polynomial.eval₂_add, Polynomial.eval₂_mul, hz, hd, mul_zero, zero_add,
    Polynomial.eval₂_one] at he
  exact zero_ne_one he

def finiteRing : ValuationSubring (RatFunc F) where
  carrier := {f | Regular a f}
  zero_mem' := by change Regular a 0; simp [Regular]
  one_mem' := by change Regular a 1; simp [Regular]
  add_mem' := fun {_ _} hf hg => reg_add a hf hg
  mul_mem' := fun {_ _} hf hg => reg_mul a hf hg
  neg_mem' := by
    intro f hf
    have he : Regular a (RatFunc.C (-1)) := by
      rw [Regular,RatFunc.denom_C,Polynomial.eval₂_one]
      exact one_ne_zero
    simpa using reg_mul a he (show Regular a f from hf)
  mem_or_inv_mem' := regular_or_inv a

theorem finiteRing_iff (f : RatFunc F) :
    f ∈ finiteRing a ↔ Polynomial.eval₂ (RingHom.id F) a f.denom ≠ 0 := Iff.rfl

@[simp] theorem finiteRing_C (x : F) : RatFunc.C x ∈ finiteRing a := by simp [finiteRing_iff]
@[simp] theorem finiteRing_X : RatFunc.X ∈ finiteRing a := by simp [finiteRing_iff]

@[simp] theorem finiteRing_poly (p : F[X]) :
    algebraMap F[X] (RatFunc F) p ∈ finiteRing a := by simp [finiteRing_iff]

def finiteResidue : finiteRing a →+* F where
  toFun f := RatFunc.eval (RingHom.id F) a f.val
  map_zero' := RatFunc.eval_zero _ _
  map_one' := RatFunc.eval_one _ _
  map_add' f g := RatFunc.eval_add _ _ f.property g.property
  map_mul' f g := RatFunc.eval_mul _ _ f.property g.property

theorem finite_res (f : RatFunc F) :
    res (finiteResidue a) f = RatFunc.eval (RingHom.id F) a f := by
  rw [res]
  split
  · rfl
  · next h =>
    rw [finiteRing_iff] at h
    exact (RatFunc.eval_eq_zero_of_eval₂_denom_eq_zero (not_ne_iff.mp h)).symm

@[simp] theorem finiteResidue_C (x : F) : res (finiteResidue a) (RatFunc.C x) = x := by
  simp [finite_res]

@[simp] theorem finiteResidue_X : res (finiteResidue a) RatFunc.X = a := by
  simp [finite_res]

@[simp] theorem finiteResidue_poly (p : F[X]) :
    res (finiteResidue a) (algebraMap F[X] (RatFunc F) p) = p.eval a := by
  simp [finite_res,RatFunc.eval]

theorem finiteResidue_surjective : Function.Surjective (finiteResidue a) := by
  intro x
  refine ⟨⟨RatFunc.C x,finiteRing_C a x⟩,?_⟩
  change RatFunc.eval (RingHom.id F) a (RatFunc.C x) = x
  simp

theorem finiteRing_inverse_iff {f : RatFunc F} (hf : f ∈ finiteRing a) (hn : f ≠ 0) :
    f⁻¹ ∈ finiteRing a ↔ res (finiteResidue a) f ≠ 0 := by
  constructor
  · intro hi hz
    have he := res_mul (finiteResidue a) hf hi
    rw [mul_inv_cancel₀ hn,res_one,hz,zero_mul] at he
    exact one_ne_zero he
  · intro h
    apply regular_inv
    rw [finite_res,RatFunc.eval] at h
    exact fun e => h (by rw [e,zero_div])

theorem finiteRing_div {f g : RatFunc F} (hf : f ∈ finiteRing a)
    (hg : g ∈ finiteRing a) (h : res (finiteResidue a) g ≠ 0) :
    f / g ∈ finiteRing a := by
  have hn : g ≠ 0 := fun e => h (e.symm ▸ res_zero (finiteResidue a))
  rw [div_eq_mul_inv]
  exact (finiteRing a).mul_mem _ _ hf ((finiteRing_inverse_iff a hg hn).mpr h)

theorem finiteResidue_div {f g : RatFunc F} (hf : f ∈ finiteRing a)
    (hg : g ∈ finiteRing a) (h : res (finiteResidue a) g ≠ 0) :
    res (finiteResidue a) (f / g) =
      res (finiteResidue a) f / res (finiteResidue a) g := by
  have hn : g ≠ 0 := fun e => h (e.symm ▸ res_zero (finiteResidue a))
  rw [eq_div_iff h,← res_mul _ (finiteRing_div a hf hg h) hg,div_mul_cancel₀ _ hn]

end GoncharovCut.Presentation.Spec
open GoncharovCut.Presentation.Spec
#print axioms finiteRing
#print axioms finiteResidue
#print axioms finite_res
#print axioms finiteResidue_surjective
#print axioms finiteRing_inverse_iff
#print axioms finiteResidue_div
