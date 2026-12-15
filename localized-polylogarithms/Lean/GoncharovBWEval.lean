import GoncharovRatSpec

/-!
# Complex evaluation of rational functions

Evaluation uses the reduced numerator and denominator, with value zero
at a pole. At an embedded ground-field point this agrees with the
totalized residue. The field laws for evaluation hold off finite sets.
-/
noncomputable section
open Filter GoncharovCut.Presentation.Spec
open scoped Polynomial
namespace GoncharovBW
variable {F : Type} [Field F] (σ : F →+* ℂ)

def ev (x : RatFunc F) (z : ℂ) : ℂ := RatFunc.eval σ z x

theorem ev_at (x : RatFunc F) (a : F) :
    ev σ x (σ a) = σ (res (finiteResidue a) x) := by
  simp [finite_res,ev,RatFunc.eval]

theorem ev_eq (x : RatFunc F) (z : ℂ) :
    ev σ x z = (x.num.map σ).eval z / (x.denom.map σ).eval z := by
  simp only [ev,RatFunc.eval,Polynomial.eval_map]

theorem ev_nonzero_poly {p : F[X]} (h : p ≠ 0) :
    ∀ᶠ z in cofinite, p.eval₂ σ z ≠ 0 := by
  rw [eventually_cofinite]
  simpa only [not_not,Polynomial.IsRoot,Polynomial.eval_map] using
    Polynomial.finite_setOf_isRoot (Polynomial.map_ne_zero (f:=σ) h)

theorem ev_diff (x : RatFunc F) (z : ℂ) (h : x.denom.eval₂ σ z ≠ 0) :
    DifferentiableAt ℂ (ev σ x) z := by
  rw [show ev σ x = fun w => (x.num.map σ).eval w / (x.denom.map σ).eval w from
    funext (ev_eq σ x)]
  exact (x.num.map σ).differentiableAt.div (x.denom.map σ).differentiableAt
    (by simpa only [Polynomial.eval_map] using h)

theorem ev_differentiableAt (z : ℂ) (x : RatFunc F) (hx : ev σ x z ≠ 0) :
    DifferentiableAt ℂ (ev σ x) z :=
  ev_diff σ x z (RatFunc.eval₂_denom_ne_zero hx)

theorem ev_mul_at (z : ℂ) (x y : RatFunc F) (hx : ev σ x z ≠ 0) (hy : ev σ y z ≠ 0) :
    ev σ (x*y) z = ev σ x z * ev σ y z :=
  RatFunc.eval_mul _ _ (RatFunc.eval₂_denom_ne_zero hx) (RatFunc.eval₂_denom_ne_zero hy)

theorem ev_regular (x : RatFunc F) (hx : x ≠ 0) :
    ∀ᶠ z in cofinite, ev σ x z ≠ 0 ∧ DifferentiableAt ℂ (ev σ x) z := by
  filter_upwards [ev_nonzero_poly σ (RatFunc.num_ne_zero hx),
    ev_nonzero_poly σ (RatFunc.denom_ne_zero x)] with z hn hd
  exact ⟨div_ne_zero hn hd,ev_diff σ x z hd⟩

theorem ev_mul (x y : RatFunc F) :
    ∀ᶠ z in cofinite, ev σ (x*y) z = ev σ x z * ev σ y z := by
  filter_upwards [ev_nonzero_poly σ (RatFunc.denom_ne_zero x),
    ev_nonzero_poly σ (RatFunc.denom_ne_zero y)] with z hx hy
  exact RatFunc.eval_mul _ _ hx hy

theorem ev_add (x y : RatFunc F) :
    ∀ᶠ z in cofinite, ev σ (x+y) z = ev σ x z + ev σ y z := by
  filter_upwards [ev_nonzero_poly σ (RatFunc.denom_ne_zero x),
    ev_nonzero_poly σ (RatFunc.denom_ne_zero y)] with z hx hy
  exact RatFunc.eval_add _ _ hx hy

@[simp] theorem ev_one (z : ℂ) : ev σ 1 z = 1 := RatFunc.eval_one _ _
@[simp] theorem ev_zero (z : ℂ) : ev σ 0 z = 0 := RatFunc.eval_zero _ _
@[simp] theorem ev_C (a : F) (z : ℂ) : ev σ (RatFunc.C a) z = σ a := RatFunc.eval_C _ _

theorem ev_sub (x y : RatFunc F) :
    ∀ᶠ z in cofinite, ev σ (x-y) z = ev σ x z - ev σ y z := by
  filter_upwards [ev_add σ (x-y) y] with z hz
  rw [sub_add_cancel] at hz
  exact eq_sub_iff_add_eq.mpr hz.symm

theorem ev_inv (x : RatFunc F) :
    ∀ᶠ z in cofinite, ev σ x⁻¹ z = (ev σ x z)⁻¹ := by
  by_cases hx : x = 0
  · simp [hx]
  filter_upwards [ev_mul σ x⁻¹ x] with z hz
  rw [inv_mul_cancel₀ hx,ev_one] at hz
  exact eq_inv_of_mul_eq_one_left hz.symm

theorem ev_div (x y : RatFunc F) :
    ∀ᶠ z in cofinite, ev σ (x/y) z = ev σ x z / ev σ y z := by
  filter_upwards [ev_mul σ x y⁻¹,ev_inv σ y] with z hm hi
  rw [div_eq_mul_inv,div_eq_mul_inv,hm,hi]

end GoncharovBW
open GoncharovBW
#print axioms ev_at
#print axioms ev_differentiableAt
#print axioms ev_mul_at
#print axioms ev_regular
#print axioms ev_mul
#print axioms ev_sub
#print axioms ev_div
