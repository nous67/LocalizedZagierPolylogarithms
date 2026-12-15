import GoncharovRatSpec

/-!
# Commutation of two residues away from finitely many parameters

Use reduced fractions in the second variable. Regularity on the
horizontal line makes the denominator nonzero on that line. The
remaining exceptional parameters are roots or poles of rational
functions in the first variable.
-/
noncomputable section
open Filter
open scoped Classical Polynomial
namespace GoncharovCut.Presentation.Spec
set_option maxHeartbeats 3300000
set_option synthInstance.maxHeartbeats 260000
set_option maxRecDepth 2600

variable {F : Type*} [Field F]

theorem generic_poly {p : F[X]} (hp : p ≠ 0) : ∀ᶠ a in cofinite, p.eval a ≠ 0 := by
  rw [eventually_cofinite]
  simpa only [not_not,Polynomial.IsRoot] using Polynomial.finite_setOf_isRoot hp

theorem generic_mem (x : RatFunc F) : ∀ᶠ a in cofinite, x ∈ finiteRing a := by
  simpa [finiteRing_iff] using generic_poly (RatFunc.denom_ne_zero x)

theorem generic_ne {x : RatFunc F} (hx : x ≠ 0) :
    ∀ᶠ a in cofinite, res (finiteResidue a) x ≠ 0 := by
  filter_upwards [generic_poly (RatFunc.num_ne_zero hx), generic_poly (RatFunc.denom_ne_zero x)]
    with a ha hb
  simpa [finite_res,RatFunc.eval] using div_ne_zero ha hb

abbrev Two (F : Type*) [Field F] := RatFunc (RatFunc F)
abbrev ev (a : F) := res (finiteResidue a)

variable (e : Two F ≃+* Two F) (b : F)

structure Cross (a : F) (z : Two F) : Prop where
  left : z ∈ finiteRing (RatFunc.C b)
  left' : ev (RatFunc.C b) z ∈ finiteRing a
  right : e z ∈ finiteRing (RatFunc.C a)
  right' : ev (RatFunc.C a) (e z) ∈ finiteRing b
  eq : ev a (ev (RatFunc.C b) z) = ev b (ev (RatFunc.C a) (e z))

def Across (z : Two F) : Prop := ∀ᶠ a in cofinite, Cross e b a z

variable {e b}
theorem Across.add {x y : Two F} (hx : Across e b x) (hy : Across e b y) :
    Across e b (x+y) := by
  unfold Across at *
  filter_upwards [hx,hy] with a h k
  have l : ev (RatFunc.C b) (x+y) = _ := res_add _ h.left k.left
  have r : ev (RatFunc.C a) (e (x+y)) = ev (RatFunc.C a) (e x) + ev (RatFunc.C a) (e y) := by rw [map_add]; exact res_add _ h.right k.right
  refine ⟨(finiteRing _).add_mem _ _ h.left k.left,?_,?_,?_,?_⟩
  · rw [l]; exact (finiteRing _).add_mem _ _ h.left' k.left'
  · rw [map_add]; exact (finiteRing _).add_mem _ _ h.right k.right
  · rw [r]; exact (finiteRing _).add_mem _ _ h.right' k.right'
  · rw [l,r]
    exact (res_add _ h.left' k.left').trans
      ((congrArg₂ (· + ·) h.eq k.eq).trans (res_add _ h.right' k.right').symm)

theorem Across.mul {x y : Two F} (hx : Across e b x) (hy : Across e b y) :
    Across e b (x*y) := by
  unfold Across at *
  filter_upwards [hx,hy] with a h k
  have l : ev (RatFunc.C b) (x*y) = _ := res_mul _ h.left k.left
  have r : ev (RatFunc.C a) (e (x*y)) = ev (RatFunc.C a) (e x) * ev (RatFunc.C a) (e y) := by rw [map_mul]; exact res_mul _ h.right k.right
  refine ⟨(finiteRing _).mul_mem _ _ h.left k.left,?_,?_,?_,?_⟩
  · rw [l]; exact (finiteRing _).mul_mem _ _ h.left' k.left'
  · rw [map_mul]; exact (finiteRing _).mul_mem _ _ h.right k.right
  · rw [r]; exact (finiteRing _).mul_mem _ _ h.right' k.right'
  · rw [l,r]
    exact (res_mul _ h.left' k.left').trans
      ((congrArg₂ (· * ·) h.eq k.eq).trans (res_mul _ h.right' k.right').symm)

theorem Across.div {x y : Two F} (hx : Across e b x) (hy : Across e b y)
    (hn : ev (RatFunc.C b) y ≠ 0) : Across e b (x/y) := by
  unfold Across at *
  filter_upwards [hx,hy,generic_ne hn] with a h k ha
  have hb : ev b (ev (RatFunc.C a) (e y)) ≠ 0 := k.eq ▸ ha
  have hr : ev (RatFunc.C a) (e y) ≠ 0 := fun h0 => hb (by rw [h0]; exact res_zero _)
  have l : ev (RatFunc.C b) (x/y) = _ := finiteResidue_div _ h.left k.left hn
  have r : ev (RatFunc.C a) (e (x/y)) = ev (RatFunc.C a) (e x) / ev (RatFunc.C a) (e y) := by
    rw [map_div₀]; exact finiteResidue_div _ h.right k.right hr
  refine ⟨finiteRing_div _ h.left k.left hn,?_,?_,?_,?_⟩
  · rw [l]; exact finiteRing_div _ h.left' k.left' ha
  · rw [map_div₀]; exact finiteRing_div _ h.right k.right hr
  · rw [r]; exact finiteRing_div _ h.right' k.right' hb
  · rw [l,r]
    exact (finiteResidue_div _ h.left' k.left' ha).trans
      ((congrArg₂ (· / ·) h.eq k.eq).trans (finiteResidue_div _ h.right' k.right' hb).symm)

variable (e b)
theorem across_poly {K : Type*} [Field K] (f : RatFunc K →+* Two F)
    (hc : ∀ x, Across e b (f (RatFunc.C x))) (ht : Across e b (f RatFunc.X))
    (p : K[X]) : Across e b (f (algebraMap K[X] (RatFunc K) p)) := by
  induction p using Polynomial.induction_on with
  | C x => rw [RatFunc.algebraMap_C]; exact hc x
  | add p q hp hq => rw [map_add,map_add]; exact hp.add hq
  | monomial n c hp =>
    rw [pow_succ,← mul_assoc,map_mul,map_mul,RatFunc.algebraMap_X]
    exact hp.mul ht

structure Switch : Prop where
  const : ∀ x : F, e (RatFunc.C (RatFunc.C x)) = RatFunc.C (RatFunc.C x)
  s : e (RatFunc.C RatFunc.X) = RatFunc.X
  t : e RatFunc.X = RatFunc.C (RatFunc.X : RatFunc F)

variable {e} (he : Switch e)
include he

theorem across_C (x : RatFunc F) : Across e b (RatFunc.C x) := by
  have hc (c : F) : Across e b (RatFunc.C (RatFunc.C c)) := by
    apply Eventually.of_forall
    intro a
    constructor <;> simp [he.const,ev]
  have hs : Across e b (RatFunc.C RatFunc.X) := by
    apply Eventually.of_forall
    intro a
    constructor <;> simp [he.s,ev]
  have h := across_poly e b (RatFunc.C : RatFunc F →+* Two F) hc hs
  have hd : ev (RatFunc.C b) (RatFunc.C (algebraMap F[X] (RatFunc F) x.denom)) ≠ 0 := by
    rw [ev,finiteResidue_C]
    exact (map_ne_zero_iff _ (IsFractionRing.injective F[X] (RatFunc F))).mpr
      (RatFunc.denom_ne_zero x)
  have hr := (h x.num).div (h x.denom) hd
  rwa [← map_div₀,RatFunc.num_div_denom] at hr

theorem across (z : Two F) (hz : z ∈ finiteRing (RatFunc.C b)) : Across e b z := by
  have ht : Across e b RatFunc.X := by
    apply Eventually.of_forall
    intro a
    constructor <;> simp [he.t,ev]
  have h := across_poly e b (RingHom.id (Two F)) (across_C b he) ht
  have hd : ev (RatFunc.C b) (algebraMap (RatFunc F)[X] (Two F) z.denom) ≠ 0 := by
    rw [ev,finiteResidue_poly]
    simpa [finiteRing_iff] using hz
  have hr := (h z.num).div (h z.denom) hd
  simpa only [RingHom.id_apply,RatFunc.num_div_denom] using hr

end GoncharovCut.Presentation.Spec
#print axioms GoncharovCut.Presentation.Spec.generic_ne
#print axioms GoncharovCut.Presentation.Spec.across
