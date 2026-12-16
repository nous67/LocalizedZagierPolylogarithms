import StationarySum
import PrimitiveBlock
import PrimitiveOrthogonality

/-! Shifts in the square-zero ideal of a finite local quotient. The
construction uses an element of the required order in the global ring. -/
noncomputable section
open IsDedekindDomain Finset
open scoped Classical
set_option maxHeartbeats 2500000
namespace ArithmeticLocalization.PrimePower
variable {R S : Type*} [CommRing R] [CommRing S]

structure Band (π : R →+* S) where
  u : S →+ R
  inj : Function.Injective u
  scale : ∀ a h, u (π a * h) = a * u h
  nil : ∀ h k, u h * u k = 0

variable {π : R →+* S}
namespace Band
variable (B : Band π)

def additive (ψ : AddChar R ℂ) : AddChar S ℂ where
  toFun h := ψ (B.u h)
  map_zero_eq_one' := by simp
  map_add_eq_mul' := by intros; rw [map_add, AddChar.map_add_eq_mul]

def multiplicative (χ : MulChar R ℂ) : AddChar S ℂ where
  toFun h := χ (1 + B.u h)
  map_zero_eq_one' := by simp
  map_add_eq_mul' h k := by
    rw [← map_mul, map_add B.u, show (1+B.u h)*(1+B.u k) = 1 + (B.u h + B.u k) by
      rw [add_mul, one_mul, mul_add, mul_one, B.nil]; ring]

theorem primitive_add {ψ : AddChar R ℂ} (hp : ψ.IsPrimitive) :
    (B.additive ψ).IsPrimitive := by
  intro a ha h
  apply hp (a := B.u a) (fun he => ha (B.inj (he.trans (map_zero _).symm)))
  ext x
  have hh := DFunLike.congr_fun h (π x)
  change ψ (B.u (a * π x)) = 1 at hh
  rw [mul_comm, B.scale, mul_comm] at hh
  exact hh

theorem primitive_mul {χ : MulChar R ℂ} (hp : WeightFive.PrimitiveBlock.Primitive χ) :
    (B.multiplicative χ).IsPrimitive := by
  intro a ha h
  have hn : B.u a ≠ 0 := fun he => ha (B.inj (he.trans (map_zero _).symm))
  obtain ⟨v,hv,hne⟩ := hp (Ideal.span {B.u a}) (mt Ideal.span_singleton_eq_bot.mp hn)
  obtain ⟨x,hx⟩ := Ideal.mem_span_singleton.mp hv
  have hh := DFunLike.congr_fun h (π x)
  change χ (1 + B.u (a * π x)) = 1 at hh
  rw [mul_comm a, B.scale, mul_comm x, ← hx, add_sub_cancel] at hh
  exact hne hh

end Band

variable [IsDedekindDomain R] (v : HeightOneSpectrum R)

/-- The shift has the form h ↦ e h for e of order d. -/
theorem exists_band {d m : ℕ} (h : m ≤ d) :
    Nonempty (Band (Ideal.Quotient.factor
      (Ideal.pow_le_pow_right (I := v.asIdeal) (Nat.le_add_left m d)))) := by
  have ht : v.asIdeal^(d+1) < v.asIdeal^d :=
    Ideal.pow_right_strictAnti _ v.ne_bot v.isPrime.ne_top (by omega)
  obtain ⟨e,he,he'⟩ := Set.exists_of_ssubset ht
  let I := v.asIdeal^(d+m)
  let J := v.asIdeal^m
  let q := Ideal.Quotient.mk I
  let f := Ideal.Quotient.mk J
  let l := Function.surjInv (Ideal.Quotient.mk_surjective (I := J))
  let u (x : R ⧸ J) := q (e * l x)
  have red (x : R) : u (f x) = q (e*x) := by
    apply Ideal.Quotient.eq.mpr
    rw [← mul_sub]
    have hy : l (f x) - x ∈ J := Ideal.Quotient.eq.mp (Function.surjInv_eq _ _)
    rw [show I = v.asIdeal^d * J by rw [← pow_add]]
    exact Ideal.mul_mem_mul he hy
  have hz : u 0 = 0 := by rw [← map_zero f, red, mul_zero, map_zero]
  let U : (R ⧸ J) →+ (R ⧸ I) :=
    { toFun := u
      map_zero' := hz
      map_add' := by
        intro x y
        obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective x
        obtain ⟨y,rfl⟩ := Ideal.Quotient.mk_surjective y
        change u (f x + f y) = u (f x) + u (f y)
        rw [← map_add, red, mul_add, map_add, red, red] }
  refine ⟨⟨U, ?_, ?_, ?_⟩⟩
  · apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective x
    change u (f x) = 0 at hx
    rw [red] at hx
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (cancel v he'
      (Ideal.Quotient.eq_zero_iff_mem.mp hx))
  · intro a x
    obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [Ideal.Quotient.factor_mk]
    change u (f a * f x) = q a * u (f x)
    rw [← map_mul, red, red, ← map_mul]
    congr 1
    ring
  · intro x y
    change q (e * l x) * q (e * l y) = 0
    rw [← map_mul, show e * l x * (e * l y) = (l x * l y) * (e*e) by ring]
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    apply Ideal.mul_mem_left
    exact Ideal.pow_le_pow_right (Nat.add_le_add_left h d)
      (by rw [pow_add]; exact Ideal.mul_mem_mul he he)

end ArithmeticLocalization.PrimePower
#print axioms ArithmeticLocalization.PrimePower.exists_band
#print axioms ArithmeticLocalization.PrimePower.Band.primitive_add
#print axioms ArithmeticLocalization.PrimePower.Band.primitive_mul
