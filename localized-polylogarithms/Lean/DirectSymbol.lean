import DirectRatio
import Midpoint

/-!
# The pair of algebraic logarithms in a midpoint symbol

For an arbitrary additive homomorphism on the group of units, an exact
midpoint solution gives a fixed vector plus one vector at each label.
The canonical instance maps through the rationalization of the units
and extends to the reals.
-/

noncomputable section
open NumberField Finset
open scoped Classical TensorProduct
namespace DirectSymbol
set_option maxHeartbeats 1000000

variable {F : Type} [Field F] {V : Type*} [AddCommGroup V]
    (ℓ : Additive Fˣ →+ V)

def logValue (x : F) : V :=
  if hx : x ≠ 0 then ℓ (Additive.ofMul (Units.mk0 x hx)) else 0

theorem log_one : logValue ℓ 1 = 0 := by
  rw [logValue, dif_pos one_ne_zero]
  rw [show Units.mk0 (1 : F) one_ne_zero = 1 from Units.ext rfl]
  exact ℓ.map_zero

theorem log_mul {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) :
    logValue ℓ (x*y) = logValue ℓ x + logValue ℓ y := by
  simp only [logValue, dif_pos (mul_ne_zero hx hy), dif_pos hx, dif_pos hy]
  rw [show Units.mk0 (x*y) (mul_ne_zero hx hy) = Units.mk0 x hx * Units.mk0 y hy from Units.ext rfl]
  exact ℓ.map_add (Additive.ofMul (Units.mk0 x hx)) (Additive.ofMul (Units.mk0 y hy))

theorem log_div {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) :
    logValue ℓ (x/y) = logValue ℓ x - logValue ℓ y := by
  rw [eq_sub_iff_add_eq, ← log_mul ℓ (div_ne_zero hx hy) hy, div_mul_cancel₀ _ hy]

theorem log_prod {C : Type*} (s : Finset C) (x : C → F) (hx : ∀ i, x i ≠ 0) :
    logValue ℓ (∏ i ∈ s, x i) = ∑ i ∈ s, logValue ℓ (x i) := by
  induction s using Finset.induction_on with
  | empty => simp [log_one]
  | @insert i s hi ih =>
    rw [prod_insert hi, sum_insert hi, log_mul ℓ (hx i) (prod_ne_zero_iff.mpr fun j _ => hx j), ih]

def offset : V × V := (-logValue ℓ 2,-logValue ℓ 2)

abbrev RationalLog (F : Type) [Field F] := ℚ ⊗[ℤ] (Additive Fˣ)
abbrev RealLog (F : Type) [Field F] := ℝ ⊗[ℚ] (RationalLog F)

def canonical (F : Type) [Field F] : Additive Fˣ →+ RealLog F :=
  ((TensorProduct.mk ℚ ℝ (RationalLog F) 1).toAddMonoidHom).comp
    ((TensorProduct.mk ℤ ℚ (Additive Fˣ) 1).toAddMonoidHom)

theorem canonical_apply {x : F} (hx : x ≠ 0) :
    logValue (canonical F) x =
      (1 : ℝ) ⊗ₜ[ℚ] ((1 : ℚ) ⊗ₜ[ℤ] Additive.ofMul (Units.mk0 x hx)) := by
  rw [logValue,dif_pos hx]
  rfl

end DirectSymbol

namespace DirectLabels.Groups
open DirectSymbol
set_option maxHeartbeats 1200000
variable {C : Type} [Fintype C] {r : ℕ} (G : Groups C r)
   {F : Type} [Field F] [NumberField F] (S : C → Finset (𝓞 F))
   {V : Type*} [AddCommGroup V] (ℓ : Additive Fˣ →+ V)

def logContribution (i : C) (a : ↥(S i)) : V × V :=
  let t := logValue ℓ (a.val : F)
  let c := if i ∈ G.c then t else 0
  ((if i ∈ G.b then t else 0) - c, (if i ∈ G.a then t else 0) - c)

theorem complement (u : Row S) (hu : ∀ i, (u i).val ≠ 0)
    (he : G.solves S (Midpoint.coeff F) u) :
    1 - G.argument S u =
      (∏ i ∈ G.b, ((u i).val : F)) / (2 * ∏ i ∈ G.c, ((u i).val : F)) := by
  have he' := (Midpoint.equation F _ _ _).mp he
  have he'' := congrArg (algebraMap (𝓞 F) F) he'
  simp only [map_add,map_prod,map_mul,map_ofNat,← RingOfIntegers.coe_eq_algebraMap] at he''
  have hn : (2 * ∏ i ∈ G.c, ((u i).val : F)) ≠ 0 := by
    refine mul_ne_zero (by norm_num) (prod_ne_zero_iff.mpr fun i _ => ?_)
    exact_mod_cast hu i
  rw [argument, sub_eq_iff_eq_add, ← add_div, add_comm, he'', div_self hn]

theorem log_affine (u : Row S) (hu : ∀ i, (u i).val ≠ 0)
    (he : G.solves S (Midpoint.coeff F) u) :
    (logValue ℓ (1-G.argument S u), logValue ℓ (G.argument S u)) =
       offset ℓ + ∑ i, G.logContribution S ℓ i (u i) := by
  let x : C → F := fun i => (u i).val
  have hx (i : C) : x i ≠ 0 := by
    unfold x
    exact_mod_cast hu i
  have hn (s : Finset C) : (∏ i ∈ s, x i) ≠ 0 := prod_ne_zero_iff.mpr fun i _ => hx i
  have h2 : (2 : F) ≠ 0 := by norm_num
  have hd := mul_ne_zero h2 (hn G.c)
  rw [G.complement S u hu he,argument, log_div ℓ (hn G.b) hd, log_div ℓ (hn G.a) hd,
    log_mul ℓ h2 (hn G.c), log_prod ℓ G.b x hx, log_prod ℓ G.a x hx, log_prod ℓ G.c x hx]
  ext <;> simp only [offset,Prod.fst_add,Prod.snd_add,Prod.fst_sum,Prod.snd_sum,
    logContribution, sum_sub_distrib,sum_ite_mem, univ_inter,x] <;> abel

end DirectLabels.Groups
#print axioms DirectSymbol.canonical_apply
#print axioms DirectSymbol.log_prod
#print axioms DirectLabels.Groups.complement
#print axioms DirectLabels.Groups.log_affine
