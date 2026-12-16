import Mathlib

/-! The root separation step in §4 for arbitrary Dedekind domains.
Dividing a polynomial difference at a root uses up at most k powers
of the prime when the other points are distinct modulo p^(k+1). -/
noncomputable section
open Polynomial IsDedekindDomain Finset
open scoped Classical
set_option maxHeartbeats 1800000
namespace ArithmeticLocalization.PrimePower
variable {R : Type*} [CommRing R] [IsDedekindDomain R] (p : HeightOneSpectrum R)

theorem remove {M : Type*} [CancelCommMonoidWithZero M] {a x y : M} (ha : Prime a)
    {k m : ℕ} (hx : ¬a^(k+1) ∣ x) (h : a^(k+m) ∣ x*y) : a^m ∣ y := by
  induction k generalizing x with
  | zero =>
    rw [zero_add, mul_comm] at h
    rw [zero_add, pow_one] at hx
    exact ha.pow_dvd_of_dvd_mul_right _ hx h
  | succ k ih =>
    by_cases hd : a ∣ x
    · obtain ⟨u,rfl⟩ := hd
      rw [Nat.succ_add, pow_succ', mul_assoc, mul_dvd_mul_iff_left ha.ne_zero] at h
      rw [pow_succ' a (k+1), mul_dvd_mul_iff_left ha.ne_zero] at hx
      exact ih hx h
    · rw [mul_comm] at h
      exact (pow_dvd_pow a (Nat.le_add_left m (k+1))).trans (ha.pow_dvd_of_dvd_mul_right _ hd h)

theorem cancel {x y : R} {k m : ℕ} (hx : x ∉ p.asIdeal^(k+1))
    (h : x*y ∈ p.asIdeal^(k+m)) : y ∈ p.asIdeal^m := by
  rw [← Ideal.dvd_span_singleton] at hx ⊢
  rw [← Ideal.dvd_span_singleton, ← Ideal.span_singleton_mul_span_singleton] at h
  exact remove p.prime hx h

/-- More than D roots in distinct classes modulo p^(k+1) force
*every* value of the polynomial to vanish modulo p^a. -/
theorem force {ι : Type*} (v : ι → R) {s : Finset ι} {k a D : ℕ}
    (distinct : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → v i - v j ∉ p.asIdeal^(k+1))
    (hcard : D < s.card) (P : R[X]) (hP : P.natDegree ≤ D)
    (roots : ∀ i ∈ s, P.eval (v i) ∈ p.asIdeal^(D*k+a)) :
    ∀ y : R, P.eval y ∈ p.asIdeal^a := by
  induction D generalizing s P with
  | zero =>
    obtain ⟨i,hi⟩ := card_pos.mp hcard
    have he := eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hP)
    intro y
    have hu := roots i hi
    rw [he, eval_C, zero_mul, zero_add] at hu
    rw [he, eval_C]
    exact hu
  | succ D ih =>
    obtain ⟨i,hi⟩ := card_pos.mp (Nat.zero_lt_succ D |>.trans hcard)
    obtain ⟨Q,hQ⟩ := X_sub_C_dvd_sub_C_eval (p := P) (a := v i)
    have small : Q.natDegree ≤ D := by
      by_cases h : Q = 0
      · simp [h]
      have ht := natDegree_sub_le P (C (P.eval (v i)))
      rw [hQ, natDegree_mul (X_sub_C_ne_zero _) h, natDegree_X_sub_C, natDegree_C] at ht
      omega
    have hd : D < (s.erase i).card := by rw [card_erase_of_mem hi]; omega
    have ev (y : R) : P.eval y - P.eval (v i) = (y - v i) * Q.eval y := by
      simpa only [eval_sub, eval_mul, eval_X, eval_C] using congrArg (eval y) hQ
    have hh (j) (hj : j ∈ s.erase i) : Q.eval (v j) ∈ p.asIdeal^(D*k+a) := by
      obtain ⟨hne,hmem⟩ := mem_erase.mp hj
      apply cancel p (distinct j hmem i hi hne)
      rw [← ev, show k + (D*k+a) = (D+1)*k+a by ring]
      exact Ideal.sub_mem _ (roots j hmem) (roots i hi)
    have hr := ih (s := s.erase i)
      (fun u hu w hw => distinct u (mem_of_mem_erase hu) w (mem_of_mem_erase hw))
      hd Q small hh
    intro y
    have hv : P.eval (v i) ∈ p.asIdeal^a :=
      Ideal.pow_le_pow_right (Nat.le_add_left _ _) (roots i hi)
    have hu : P.eval y - P.eval (v i) ∈ p.asIdeal^a := by
      rw [ev]
      exact Ideal.mul_mem_left _ (y - v i) (hr y)
    simpa using Ideal.add_mem _ hu hv

end ArithmeticLocalization.PrimePower
#print axioms ArithmeticLocalization.PrimePower.force
