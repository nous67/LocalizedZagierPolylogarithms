import GoncharovFinitePotential
import GoncharovSmallResidues

/-!
# A logarithm on rational numbers from the short-residue square identity

For each short first argument, a vanishing condition on products below p
determines the mean term of the commuting-square potential. Its values on
positive lifts are logarithmic on products below p. Extending by zero at
all primes at least p gives a logarithm on nonzero rational numbers.
-/
noncomputable section
namespace GoncharovFarey

variable {V : Type*} [AddCommGroup V]
variable (p : ℕ) [hp : Fact p.Prime]

/-- The positive lift of a residue unit. -/
def lift (a : (ZMod p)ˣ) := (a : ZMod p).val

theorem lift_pos (a : (ZMod p)ˣ) : 0 < lift p a := ZMod.val_pos.mpr a.ne_zero

theorem lift_lt (a : (ZMod p)ˣ) : lift p a < p := ZMod.val_lt _

theorem lift_one : lift p 1 = 1 := ZMod.val_one'' hp.out.ne_one

theorem lift_cast (a : (ZMod p)ˣ) : (lift p a : ZMod p) = a := ZMod.natCast_zmod_val _

theorem lift_short {a : (ZMod p)ˣ} (h : lift p a ≤ p.sqrt) : a ∈ short p :=
  Or.inr ⟨_,lift_pos p a,h,(lift_cast p a).symm⟩

omit hp in
theorem one_short_of_product {a b : ℕ} (hab : a * b < p) :
    a ≤ p.sqrt ∨ b ≤ p.sqrt := by
  by_contra! h
  exact (Nat.lt_succ_sqrt p).not_ge ((Nat.mul_le_mul h.1 h.2).trans hab.le)

section Extension
variable (W : ℕ → V)

/-- Additively extend prime values with multiplicities. -/
def factorSum (n : ℕ) : V := (n.primeFactorsList.map W).sum

theorem factorSum_mul {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) :
    factorSum W (m*n) = factorSum W m + factorSum W n := by
  unfold factorSum
  rw [((Nat.perm_primeFactorsList_mul hm hn).map W).sum_eq, List.map_append, List.sum_append]

theorem factorSum_prime {q : ℕ} (hq : Nat.Prime q) : factorSum W q = W q := by
  simp [factorSum,Nat.primeFactorsList_prime hq]

/-- Evaluate a weighted sum of prime orders on a rational argument. -/
def ratLog (q : ℚ) : V := factorSum W q.num.natAbs - factorSum W q.den

theorem ratLog_nat (a : ℕ) : ratLog W a = factorSum W a := by
  simp [ratLog,factorSum]

theorem ratLog_mul {x y : ℚ} (hx : x ≠ 0) (hy : y ≠ 0) :
    ratLog W (x*y) = ratLog W x + ratLog W y := by
  have nz (z : ℚ) (hz : z ≠ 0) : z.num.natAbs ≠ 0 :=
    Int.natAbs_ne_zero.mpr (Rat.num_ne_zero.mpr hz)
  have e := congrArg Int.natAbs (Rat.mul_num_den' x y)
  simp only [Int.natAbs_mul,Int.natAbs_natCast] at e
  have h := congrArg (factorSum W) e
  rw [factorSum_mul W (mul_ne_zero (nz _ (mul_ne_zero hx hy)) x.den_nz) y.den_nz,
    factorSum_mul W (nz _ (mul_ne_zero hx hy)) x.den_nz,
    factorSum_mul W (mul_ne_zero (nz _ hx) (nz _ hy)) (x*y).den_nz,
    factorSum_mul W (nz _ hx) (nz _ hy)] at h
  unfold ratLog
  rw [sub_eq_iff_eq_add]
  calc
    _ = factorSum W (x*y).num.natAbs + factorSum W x.den + factorSum W y.den -
        factorSum W y.den - factorSum W x.den := by abel
    _ = _ := by rw [h]; abel

end Extension

/-- Choose the unique unit with representative n when n is in the lift interval. -/
theorem exists_lift {n : ℕ} (hn : 0 < n) (hlt : n < p) :
    ∃ x : (ZMod p)ˣ, lift p x = n := by
  have h : (n : ZMod p) ≠ 0 := by
    rw [← ZMod.val_ne_zero, ZMod.val_natCast_of_lt hlt]
    exact hn.ne'
  exact ⟨Units.mk0 _ h, ZMod.val_natCast_of_lt hlt⟩

/-- Extend a potential by zero on larger primes, before taking the factor sum. -/
def weights (F : (ZMod p)ˣ → V) (n : ℕ) : V :=
  if h : 0 < n ∧ n < p then F (exists_lift p h.1 h.2).choose else 0

theorem lift_injective : Function.Injective (lift p) := by
  intro a b h
  apply Units.ext
  rw [← lift_cast p a, ← lift_cast p b, h]

theorem weights_lift (F : (ZMod p)ˣ → V) (a : (ZMod p)ˣ) :
    weights p F (lift p a) = F a := by
  unfold weights
  rw [dif_pos ⟨lift_pos p a,lift_lt p a⟩]
  exact congrArg F (lift_injective p (exists_lift p (lift_pos p a) (lift_lt p a)).choose_spec)

theorem weights_large (F : (ZMod p)ˣ → V) {q : ℕ} (hq : q.Prime) (h : p ≤ q) :
    ratLog (weights p F) q = 0 := by
  rw [ratLog_nat, factorSum_prime _ hq, weights, dif_neg (by omega)]

/-- A logarithmic rule for products of lifts below p extends to all rationals. -/
theorem ratLog_of_lift (F : (ZMod p)ˣ → V) (hF : F 1 = 0)
    (hmul : ∀ a b : (ZMod p)ˣ, lift p a * lift p b < p → F (a*b) = F a + F b)
    (x : (ZMod p)ˣ) : ratLog (weights p F) (lift p x) = F x := by
  rw [ratLog_nat]
  generalize hx : lift p x = n
  induction n using Nat.recOnMul generalizing x with
  | zero => exact ((lift_pos p x).ne' hx).elim
  | one =>
    have h := lift_injective p (hx.trans (lift_one p).symm)
    simp [h,hF,factorSum]
  | prime q hq => rw [factorSum_prime _ hq,← hx,weights_lift]
  | mul m n ihm ihn =>
    have hpos : 0 < m*n := hx ▸ lift_pos p x
    have hlt : m*n < p := hx ▸ lift_lt p x
    have hm : 0 < m := Nat.pos_of_mul_pos_right hpos
    have hn : 0 < n := Nat.pos_of_mul_pos_left hpos
    obtain ⟨a,ha⟩ := exists_lift p hm ((Nat.le_mul_of_pos_right m hn).trans_lt hlt)
    obtain ⟨b,hb⟩ := exists_lift p hn ((Nat.le_mul_of_pos_left n hm).trans_lt hlt)
    have hprod : lift p a * lift p b < p := by rwa [ha,hb]
    have heq : x = a*b := by
      apply lift_injective p
      rw [hx,← ha,← hb]
      exact (ZMod.val_mul_of_lt hprod).symm
    rw [factorSum_mul _ hm.ne' hn.ne',ihm a ha,ihn b hb,heq,hmul a b hprod]

theorem ratLog_neg (W : ℕ → V) (x : ℚ) : ratLog W (-x) = ratLog W x := by
  simp [ratLog]

theorem ratLog_div (W : ℕ → V) {x y : ℚ} (hx : x ≠ 0) (hy : y ≠ 0) :
    ratLog W (x/y) = ratLog W x - ratLog W y := by
  rw [eq_sub_iff_add_eq,← ratLog_mul W (div_ne_zero hx hy) hy,div_mul_cancel₀ _ hy]

variable [Module ℚ V]

/-- The potential rule on short generators suffices for all lift products below p. -/
theorem short_logarithmic (T : (ZMod p)ˣ → (ZMod p)ˣ → V)
    (hc : ∀ x ∈ short p, ∀ y ∈ short p, ∀ b, T x b + T y (x*b) = T y b + T x (y*b))
    (hz : ∀ a b, lift p a ≤ p.sqrt → lift p a * lift p b < p → T a b = 0)
    (hneg : ∀ b, T (-1) b = -T (-1) ((-1)*b)) :
    ∃ F : (ZMod p)ˣ → V, F 1 = 0 ∧
      (∀ a b, lift p a * lift p b < p → F (a*b) = F a + F b) ∧
      (∀ a b, lift p a ≤ p.sqrt → T a b = F a + F b - F (a*b)) ∧
      (∀ b, T (-1) b = F b - F ((-1)*b)) := by
  obtain ⟨F,hF,hs,hn⟩ := signed_potential (short p) T (short_generate p) hc
  have hpos (a b : (ZMod p)ˣ) (ha : lift p a ≤ p.sqrt) :
      T a b = F a + F b - F (a*b) :=
    hs a (lift_short p ha) (hz a 1 ha (by rw [lift_one,mul_one]; exact lift_lt p a)) b
  refine ⟨F,hF,?_,hpos,hn _ (Or.inl rfl) hneg⟩
  have hsmall (a b : (ZMod p)ˣ) (ha : lift p a ≤ p.sqrt) (hab : lift p a * lift p b < p) :
      F (a*b) = F a + F b :=
    (sub_eq_zero.mp ((hpos a b ha).symm.trans (hz a b ha hab))).symm
  intro a b hab
  rcases one_short_of_product p hab with ha|hb
  · exact hsmall a b ha hab
  · rw [mul_comm,add_comm]
    exact hsmall b a hb (by rwa [mul_comm])

/-- A single logarithm, supported on primes strictly below p, recovers the
positive and signed rows of the commuting square. -/
theorem short_ratLog (T : (ZMod p)ˣ → (ZMod p)ˣ → V)
    (hc : ∀ x ∈ short p, ∀ y ∈ short p, ∀ b, T x b + T y (x*b) = T y b + T x (y*b))
    (hz : ∀ a b, lift p a ≤ p.sqrt → lift p a * lift p b < p → T a b = 0)
    (hneg : ∀ b, T (-1) b = -T (-1) ((-1)*b)) :
    ∃ L : ℚ → V, (∀ x y : ℚ, x ≠ 0 → y ≠ 0 → L (x*y) = L x + L y) ∧
      (∀ q : ℕ, q.Prime → p ≤ q → L q = 0) ∧
      (∀ a b, lift p a ≤ p.sqrt →
        T a b = L ((lift p a : ℚ) * lift p b / lift p (a*b))) ∧
      (∀ b, T (-1) b = L (-(lift p b : ℚ) / lift p ((-1)*b))) := by
  obtain ⟨F,hF,hmul,hpos,hn⟩ := short_logarithmic p T hc hz hneg
  have hval := ratLog_of_lift p F hF hmul
  have nz (x : (ZMod p)ˣ) : (lift p x : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (lift_pos p x).ne'
  refine ⟨ratLog (weights p F),fun _ _ => ratLog_mul _,fun _ => weights_large p F,?_,?_⟩
  · intro a b ha
    rw [ratLog_div _ (mul_ne_zero (nz a) (nz b)) (nz _),
      ratLog_mul _ (nz a) (nz b), hval,hval,hval]
    exact hpos a b ha
  · intro b
    rw [ratLog_div _ (neg_ne_zero.mpr (nz b)) (nz _),ratLog_neg,hval,hval]
    exact hn b

end GoncharovFarey
#print axioms GoncharovFarey.ratLog_mul
#print axioms GoncharovFarey.ratLog_of_lift
#print axioms GoncharovFarey.short_logarithmic
#print axioms GoncharovFarey.short_ratLog
