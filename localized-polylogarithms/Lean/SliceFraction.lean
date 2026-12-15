import Mathlib

/-!
# Derivations on fraction fields

A derivation of a domain extends uniquely to its fraction field. We verify
the quotient rule directly, allowing an arbitrary ground ring and any
chosen fraction field compatible with the ground algebra structure.
-/

noncomputable section
namespace SliceFraction
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 160000

variable {k A : Type*} [CommRing k] [CommRing A] [Algebra k A]
    (K : Type*) [Field K] [Algebra A K] [IsFractionRing A K]

theorem map_ne {q : A} (hq : q ≠ 0) : algebraMap A K q ≠ 0 :=
  mt IsFractionRing.to_map_eq_zero_iff.mp hq

variable (D : Derivation k A A)

def quotient (p q : A) : K :=
  algebraMap A K (q * D p - p * D q) / algebraMap A K (q ^ 2)

theorem quotient_congr [IsDomain A] {p q a b : A} (hq : q ≠ 0) (hb : b ≠ 0)
    (h : p * b = a * q) : quotient K D p q = quotient K D a b := by
  have dh := congrArg D h
  simp only [Derivation.leibniz,smul_eq_mul] at dh
  unfold quotient
  rw [div_eq_div_iff (map_ne K (pow_ne_zero _ hq))
    (map_ne K (pow_ne_zero _ hb)),← map_mul,← map_mul]
  apply congrArg (algebraMap A K)
  linear_combination q * b * dh - (q * D b + D q * b) * h

theorem quotient_add (p a : A) {q b : A} (hq : q ≠ 0) (hb : b ≠ 0) :
    quotient K D (p * b + q * a) (q * b) = quotient K D p q + quotient K D a b := by
  have hq' := map_ne K hq
  have hb' := map_ne K hb
  simp only [quotient,Derivation.leibniz,smul_eq_mul,map_sub,map_add,map_mul,map_pow]
  field_simp
  ring

theorem quotient_mul (p a : A) {q b : A} (hq : q ≠ 0) (hb : b ≠ 0) :
    quotient K D (p * a) (q * b) =
      algebraMap A K p / algebraMap A K q * quotient K D a b +
      algebraMap A K a / algebraMap A K b * quotient K D p q := by
  have hq' := map_ne K hq
  have hb' := map_ne K hb
  simp only [quotient,Derivation.leibniz,smul_eq_mul,map_sub,map_add,map_mul,map_pow]
  field_simp
  ring

variable {K} [IsDomain A]

theorem represent (A : Type*) [CommRing A] [IsDomain A] [Algebra A K] [IsFractionRing A K]
    (x : K) : ∃ p q : A, q ≠ 0 ∧ algebraMap A K p / algebraMap A K q = x := by
  obtain ⟨p,q,hq,he⟩ := IsFractionRing.div_surjective (A:=A) x
  exact ⟨p,q,mem_nonZeroDivisors_iff_ne_zero.mp hq,he⟩

theorem exists_diff (x : K) : ∃ z : K, ∀ p q : A, q ≠ 0 →
    algebraMap A K p / algebraMap A K q = x → z = quotient K D p q := by
  obtain ⟨a,b,hb,rfl⟩ := represent A x
  refine ⟨quotient K D a b,fun p q hq he => quotient_congr K D hb hq ?_⟩
  apply IsFractionRing.injective A K
  rw [map_mul,map_mul]
  exact (div_eq_div_iff (map_ne K hb) (map_ne K hq)).mp he.symm

def diff (x : K) : K := (exists_diff D x).choose

variable (K) in
theorem diff_div (p : A) {q : A} (hq : q ≠ 0) :
    diff D (algebraMap A K p / algebraMap A K q) = quotient K D p q :=
  (exists_diff D _).choose_spec p q hq rfl

variable (K) in
theorem diff_apply (p : A) : diff D (algebraMap A K p) = algebraMap A K (D p) := by
  simpa [quotient] using diff_div K D p (one_ne_zero : (1 : A) ≠ 0)

theorem diff_add (x y : K) : diff D (x + y) = diff D x + diff D y := by
  obtain ⟨p,q,hq,rfl⟩ := represent A x
  obtain ⟨a,b,hb,rfl⟩ := represent A y
  rw [diff_div K D p hq,diff_div K D a hb,div_add_div _ _ (map_ne K hq) (map_ne K hb),
    ← map_mul,← map_mul,← map_add,← map_mul,diff_div K D _ (mul_ne_zero hq hb),
    quotient_add K D _ _ hq hb]

theorem diff_mul (x y : K) : diff D (x * y) = x * diff D y + y * diff D x := by
  obtain ⟨p,q,hq,rfl⟩ := represent A x
  obtain ⟨a,b,hb,rfl⟩ := represent A y
  rw [diff_div K D p hq,diff_div K D a hb,div_mul_div_comm,← map_mul,← map_mul,
    diff_div K D _ (mul_ne_zero hq hb),quotient_mul K D _ _ hq hb]

variable (K) [Algebra k K] [IsScalarTower k A K]

/-- Extend to an arbitrary chosen field of fractions. -/
def extendTo : Derivation k K K where
  toFun := diff D
  map_add' := diff_add D
  map_smul' c x := by
    change diff D (c • x) = c • diff D x
    rw [Algebra.smul_def,Algebra.smul_def,IsScalarTower.algebraMap_apply k A K,
      diff_mul,diff_apply,D.map_algebraMap,map_zero,mul_zero,add_zero]
  leibniz' := diff_mul D
  map_one_eq_zero' := by
    change diff D (1:K) = 0
    simpa using diff_apply K D 1

@[simp] theorem extendTo_apply (p : A) :
    extendTo K D (algebraMap A K p) = algebraMap A K (D p) :=
  diff_apply K D p

theorem extendTo_div (p : A) {q : A} (hq : q ≠ 0) :
    extendTo K D (algebraMap A K p / algebraMap A K q) =
      algebraMap A K (q * D p - p * D q) / algebraMap A K (q ^ 2) :=
  diff_div K D p hq

theorem extendTo_div_eq_zero (p : A) {q : A} (hq : q ≠ 0) :
    extendTo K D (algebraMap A K p / algebraMap A K q) = 0 ↔ q * D p = p * D q := by
  rw [extendTo_div K D p hq,div_eq_zero_iff,or_iff_left (map_ne K (pow_ne_zero _ hq)),
    IsFractionRing.to_map_eq_zero_iff,sub_eq_zero]

theorem extendTo_unique (E : Derivation k K K)
    (h : ∀ p : A, E (algebraMap A K p) = algebraMap A K (D p)) :
    E = extendTo K D := by
  apply Derivation.ext
  intro x
  obtain ⟨p,q,_,rfl⟩ := represent A x
  rw [E.leibniz_div,(extendTo K D).leibniz_div,h,h,extendTo_apply,extendTo_apply]

/-- The extension to the canonical fraction field. -/
def extend : Derivation k (FractionRing A) (FractionRing A) :=
  extendTo (FractionRing A) D

@[simp] theorem extend_apply (p : A) :
    extend D (algebraMap A (FractionRing A) p) = algebraMap A (FractionRing A) (D p) :=
  extendTo_apply (FractionRing A) D p

theorem extend_unique (E : Derivation k (FractionRing A) (FractionRing A))
    (h : ∀ p : A, E (algebraMap A (FractionRing A) p) = algebraMap A (FractionRing A) (D p)) :
    E = extend D := extendTo_unique (FractionRing A) D E h

end SliceFraction

#print axioms SliceFraction.quotient_congr
#print axioms SliceFraction.extendTo
#print axioms SliceFraction.extendTo_div_eq_zero
#print axioms SliceFraction.extendTo_unique
#print axioms SliceFraction.extend_apply
#print axioms SliceFraction.extend_unique
