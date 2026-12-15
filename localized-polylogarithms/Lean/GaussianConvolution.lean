import Mathlib

/-!
# The convolution coefficients for the Gaussian zeta function

Splitting the divisors at one prime isolates the terms with a factor
of the prime. The other terms agree before and after removing that
prime. The resulting recursion includes the ramified prime two.
-/
noncomputable section
namespace ZagierGaussian

def coeff (n : ℕ) : ℂ := ∑ d ∈ n.divisors, (ZMod.χ₄ d : ℂ)

theorem coeff_one : coeff 1 = 1 := by
  simp [coeff]

private def rest (p n : ℕ) : ℂ :=
  ∑ d ∈ n.divisors with ¬p ∣ d, (ZMod.χ₄ d : ℂ)

private theorem rest_mul (p n : ℕ) (hp : Nat.Prime p) (hn : n ≠ 0) :
    rest p (p*n) = rest p n := by
  unfold rest
  apply Finset.sum_congr _ (fun _ _ => rfl)
  ext d
  simp only [Finset.mem_filter,Nat.mem_divisors,mul_ne_zero hp.ne_zero hn,hn,
    ne_eq,not_false_eq_true,and_true]
  exact ⟨fun h => ⟨(hp.coprime_iff_not_dvd.mpr h.2).symm.dvd_of_dvd_mul_left h.1,h.2⟩,
    fun h => ⟨dvd_mul_of_dvd_right h.1 _,h.2⟩⟩

private theorem split_mul (p n : ℕ) (hp : Nat.Prime p) (hn : n ≠ 0) :
    coeff (p*n) = (ZMod.χ₄ p : ℂ) * coeff n + rest p n := by
  rw [← rest_mul p n hp hn,coeff,coeff,← Finset.sum_filter_add_sum_filter_not
    _ (fun d => p ∣ d),Finset.mul_sum]
  congr 1
  symm
  refine Finset.sum_bij (fun d _ => p*d) ?_ ?_ ?_ ?_
  · intro d hd
    exact Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr
      ⟨mul_dvd_mul_left _ (Nat.mem_divisors.mp hd).1,mul_ne_zero hp.ne_zero hn⟩,
      dvd_mul_right _ _⟩
  · intro a _ b _ h
    exact mul_left_cancel₀ hp.ne_zero h
  · intro d hd
    obtain ⟨h,hd⟩ := Finset.mem_filter.mp hd
    obtain ⟨e,rfl⟩ := hd
    exact ⟨e,Nat.mem_divisors.mpr ⟨(mul_dvd_mul_iff_left hp.ne_zero).mp
      (Nat.mem_divisors.mp h).1,hn⟩,rfl⟩
  · intro d _
    rw [Nat.cast_mul,map_mul,Int.cast_mul]

private theorem split_prime (p n : ℕ) (hp : Nat.Prime p) (hn : n ≠ 0) :
    coeff n = (ZMod.χ₄ p : ℂ) * (if p ∣ n then coeff (n/p) else 0) + rest p n := by
  by_cases h : p ∣ n
  · obtain ⟨m,rfl⟩ := h
    have hm := right_ne_zero_of_mul hn
    rw [if_pos (dvd_mul_right _ _),Nat.mul_div_cancel_left _ hp.pos,
      rest_mul p m hp hm,split_mul p m hp hm]
  · rw [if_neg h,mul_zero,zero_add,rest,Finset.filter_true_of_mem]
    · rfl
    · exact fun d hd hd' => h (hd'.trans (Nat.mem_divisors.mp hd).1)

theorem coeff_rec (p n : ℕ) (hp : Nat.Prime p) (hn : n ≠ 0) (hd : p ∣ n) :
    coeff n + (ZMod.χ₄ p : ℂ) * (if p^2 ∣ n then coeff (n / p^2) else 0) =
      (1 + (ZMod.χ₄ p : ℂ)) * coeff (n / p) := by
  obtain ⟨m,rfl⟩ := hd
  have hm := right_ne_zero_of_mul hn
  simp only [sq, mul_dvd_mul_iff_left hp.ne_zero, ← Nat.div_div_eq_div_mul,
    Nat.mul_div_cancel_left _ hp.pos]
  linear_combination split_mul p m hp hm - split_prime p m hp hm

theorem coeff_eq_convolution :
    coeff = LSeries.convolution 1 (fun n : ℕ => (ZMod.χ₄ n : ℂ)) := by
  rw [LSeries.convolution_def]
  funext n
  simp only [Pi.one_apply,one_mul]
  exact (Nat.sum_divisorsAntidiagonal' (fun _ d => (ZMod.χ₄ d : ℂ))).symm

theorem char_summable {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable (fun n : ℕ => (ZMod.χ₄ n : ℂ)) s := by
  refine LSeriesSummable_of_bounded_of_one_lt_re (m:=1) (fun n _ => ?_) hs
  simp only [ZMod.χ₄_nat_eq_if_mod_four]
  split_ifs <;> norm_num

theorem conv_hasSum {s : ℂ} (hs : 1 < s.re) :
    LSeriesHasSum coeff s (riemannZeta s * LSeries (fun n : ℕ => (ZMod.χ₄ n : ℂ)) s) := by
  rw [coeff_eq_convolution]
  exact (LSeriesHasSum_one hs).convolution (char_summable hs).LSeriesHasSum

theorem conv_value :
    LSeries coeff 2 = riemannZeta 2 * LSeries (fun n : ℕ => (ZMod.χ₄ n : ℂ)) 2 :=
  (conv_hasSum (s:=2) (by norm_num)).LSeries_eq

end ZagierGaussian
#print axioms ZagierGaussian.coeff_one
#print axioms ZagierGaussian.coeff_rec
#print axioms ZagierGaussian.conv_hasSum
#print axioms ZagierGaussian.conv_value
