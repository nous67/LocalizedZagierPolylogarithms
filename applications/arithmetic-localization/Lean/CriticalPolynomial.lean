import PrimePowerMean

/-! The polynomial after clearing the logarithmic derivative in (21)
or the derivative in (22). A single distinguished pole controls the
valuation of its constant coefficient. -/
noncomputable section
open Polynomial IsDedekindDomain Finset
open scoped Classical
set_option maxHeartbeats 1800000
namespace ArithmeticLocalization.PrimePower
variable {R : Type*} [CommRing R] [IsDedekindDomain R] (p : HeightOneSpectrum R)

variable {ι : Type*} [Fintype ι]

def numerator (s w : ι → R) (t : ℕ) : R[X] :=
  ∑ i, C (w i) * ∏ j ∈ univ.erase i, (X + C (s j))^(t+1)

theorem degree_bound (s w : ι → R) (t : ℕ) :
    (numerator s w t).natDegree ≤ (t+1) * (Fintype.card ι - 1) := by
  refine natDegree_sum_le_of_forall_le _ _ fun i _ =>
    (natDegree_C_mul_le _ _).trans ((natDegree_prod_le _ _).trans ?_)
  refine le_trans (sum_le_sum fun j _ => (natDegree_pow_le.trans
    (show (t+1)*(X + C (s j)).natDegree ≤ t+1 by simp))) ?_
  rw [sum_const, smul_eq_mul, card_erase_of_mem (mem_univ _), card_univ, mul_comm]

omit [IsDedekindDomain R] in
theorem evaluation (s w : ι → R) (t : ℕ) (x : R) :
    (numerator s w t).eval x =
      ∑ i, w i * ∏ j ∈ univ.erase i, (x + s j)^(t+1) := by
  change evalRingHom x _ = _
  simp only [numerator, map_sum, map_mul, map_prod, map_pow, map_add]
  simp

omit [IsDedekindDomain R] in
theorem constant {s : ι → R} (w : ι → R) (t : ℕ) {i : ι} (hi : s i = 0) :
    (numerator s w t).eval 0 = w i * ∏ j ∈ univ.erase i, s j^(t+1) := by
  simp only [evaluation, zero_add]
  apply sum_eq_single_of_mem i (mem_univ _)
  intro j _ hji
  rw [prod_eq_zero (mem_erase.mpr ⟨hji.symm,mem_univ _⟩)
    (by rw [hi, zero_pow (Nat.succ_ne_zero t)]), mul_zero]

theorem product_precision {x y : R} {a b : ℕ}
    (hx : x ∉ p.asIdeal^(a+1)) (hy : y ∉ p.asIdeal^(b+1)) :
    x*y ∉ p.asIdeal^(a+b+1) := by
  rw [add_assoc]
  exact fun h => hy (cancel p hx h)

theorem power_precision {x : R} {a : ℕ} (hx : x ∉ p.asIdeal^(a+1)) (n : ℕ) :
    x^n ∉ p.asIdeal^(n*a+1) := by
  induction n with
  | zero => simpa using ((Ideal.ne_top_iff_one p.asIdeal).mp p.isPrime.ne_top)
  | succ n ih =>
    rw [pow_succ x, Nat.succ_mul]
    exact product_precision p ih hx

omit [Fintype ι] in
theorem many_precision (s : ι → R) {a : ℕ} {u : Finset ι}
    (hs : ∀ i ∈ u, s i ∉ p.asIdeal^(a+1)) :
    (∏ i ∈ u, s i) ∉ p.asIdeal^(u.card*a+1) := by
  induction u using Finset.induction_on with
  | empty => simpa using ((Ideal.ne_top_iff_one p.asIdeal).mp p.isPrime.ne_top)
  | @insert i u hi ih =>
    rw [prod_insert hi, card_insert_of_notMem hi, Nat.succ_mul, add_comm (u.card*a)]
    exact product_precision p (hs _ (mem_insert_self ..))
      (ih fun j hj => hs j (mem_insert_of_mem hj))

theorem separated {s w : ι → R} {i : ι} {a b t m : ℕ} (hi : s i = 0)
    (hw : w i ∉ p.asIdeal^(a+1))
    (hs : ∀ j, j ≠ i → s j ∉ p.asIdeal^(b+1))
    (budget : a + (Fintype.card ι - 1)*((t+1)*b) < m) :
    (numerator s w t).eval 0 ∉ p.asIdeal^m := by
  rw [constant w t hi]
  have h := many_precision p (fun j => s j^(t+1)) (u := univ.erase i)
    (fun j hj => power_precision p (hs _ (mem_erase.mp hj).1) (t+1))
  rw [card_erase_of_mem (mem_univ i), card_univ] at h
  exact fun he => product_precision p hw h (Ideal.pow_le_pow_right budget he)

end ArithmeticLocalization.PrimePower
#print axioms ArithmeticLocalization.PrimePower.degree_bound
#print axioms ArithmeticLocalization.PrimePower.separated
