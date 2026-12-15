import SliceResidue

/-!
# A derivation on the one-variable rational function field

The quotient formula is independent of the representation of a fraction.
This supplies an actual derivation for use in the minimal relation lemma.
-/

noncomputable section
open Polynomial
namespace SliceResidue
set_option maxHeartbeats 2200000

variable {K : Type*} [Field K]

theorem quotient_congr {p q a b : K[X]} (hq : q ≠ 0) (hb : b ≠ 0)
    (h : p * b = a * q) : quotient p q = quotient a b := by
  have dh := congrArg derivative h
  rw [derivative_mul,derivative_mul] at dh
  unfold quotient
  rw [div_eq_div_iff (RatFunc.algebraMap_ne_zero (pow_ne_zero _ hq))
    (RatFunc.algebraMap_ne_zero (pow_ne_zero _ hb)),← map_mul,← map_mul]
  apply congrArg (algebraMap K[X] (RatFunc K))
  linear_combination q * b * dh - (q * derivative b + derivative q * b) * h

theorem quotient_add (p a : K[X]) {q b : K[X]} (hq : q ≠ 0) (hb : b ≠ 0) :
    quotient (p * b + q * a) (q * b) = quotient p q + quotient a b := by
  have hq' := RatFunc.algebraMap_ne_zero hq
  have hb' := RatFunc.algebraMap_ne_zero hb
  simp only [quotient,derivative_mul,map_sub,map_add,map_mul,map_pow]
  field_simp
  ring

theorem quotient_mul (p a : K[X]) {q b : K[X]} (hq : q ≠ 0) (hb : b ≠ 0) :
    quotient (p * a) (q * b) =
      algebraMap K[X] (RatFunc K) p / algebraMap K[X] (RatFunc K) q * quotient a b +
      algebraMap K[X] (RatFunc K) a / algebraMap K[X] (RatFunc K) b * quotient p q := by
  have hq' := RatFunc.algebraMap_ne_zero hq
  have hb' := RatFunc.algebraMap_ne_zero hb
  simp only [quotient,derivative_mul,map_sub,map_add,map_mul,map_pow]
  field_simp
  ring

theorem diff_add (x y : RatFunc K) : diff (x + y) = diff x + diff y := by
  exact (quotient_congr (x+y).denom_ne_zero (mul_ne_zero x.denom_ne_zero y.denom_ne_zero)
    (x.num_denom_add y)).trans (quotient_add _ _ x.denom_ne_zero y.denom_ne_zero)

theorem diff_mul (x y : RatFunc K) : diff (x * y) = x * diff y + y * diff x := by
  refine (quotient_congr (x*y).denom_ne_zero (mul_ne_zero x.denom_ne_zero y.denom_ne_zero)
    (x.num_denom_mul y)).trans ?_
  rw [quotient_mul _ _ x.denom_ne_zero y.denom_ne_zero,x.num_div_denom,y.num_div_denom]
  rfl

@[simp] theorem diff_C (a : K) : diff (RatFunc.C a) = 0 := by simp [diff,quotient]

@[simp] theorem diff_X : diff (RatFunc.X : RatFunc K) = 1 := by simp [diff,quotient]

def derivation (K : Type*) [Field K] : Derivation K (RatFunc K) (RatFunc K) where
  toFun := diff
  map_add' := diff_add
  map_smul' c x := by
    change diff (c • x) = c • diff x
    rw [RatFunc.smul_eq_C_mul,diff_mul,diff_C,mul_zero,add_zero,RatFunc.smul_eq_C_mul]
  leibniz' := diff_mul
  map_one_eq_zero' := by change diff (1 : RatFunc K) = 0; simp [diff,quotient]

@[simp] theorem derivation_X : derivation K RatFunc.X = 1 := diff_X

theorem derivation_unique (D : Derivation K (RatFunc K) (RatFunc K))
    (hD : D RatFunc.X = 1) : D = derivation K :=
  DFunLike.ext _ _ (of_derivation D hD)

theorem kernel [CharZero K] (r : RatFunc K) :
    derivation K r = 0 ↔ ∃ c : K, r = RatFunc.C c := by
  refine ⟨fun h => diff_eq_zero h,?_⟩
  rintro ⟨c,rfl⟩
  exact diff_C c

theorem canonical_residues [CharZero K] {r : RatFunc K} {A B : K}
    (h : derivation K r = RatFunc.C A / RatFunc.X + RatFunc.C B / (1 - RatFunc.X)) :
    A = 0 ∧ B = 0 ∧ ∃ c : K, r = RatFunc.C c :=
  derivation_residues _ derivation_X h

end SliceResidue

#print axioms SliceResidue.quotient_congr
#print axioms SliceResidue.derivation
#print axioms SliceResidue.derivation_unique
#print axioms SliceResidue.kernel
#print axioms SliceResidue.canonical_residues
