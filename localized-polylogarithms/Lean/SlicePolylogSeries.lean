import SlicePolylog
import SliceTopCorrection

/-!
# Complex series underlying the actual corrected period

The Bernoulli correction is indexed by its degree in the real logarithm.
The formal polynomial in the logarithm and polylogarithm chain uses the
opposite order. Reversing the finite sum identifies the two expressions.
-/
noncomputable section
open PeriodCriterion SliceTop Finset
open scoped ComplexConjugate
namespace SlicePolylog
set_option maxHeartbeats 1700000

def raw (m : ℕ) (z : ℂ) : ℂ :=
  ∑ i ∈ range m, (correction i z : ℂ) * polylog (m-i) z

theorem zagier_raw (m : ℕ) (z : ℂ) : zagier m z = component m (raw m z) := rfl

theorem polylog_conj (m : ℕ) (z : ℂ) : polylog m (conj z) = conj (polylog m z) := by
  rw [polylog,polylog,Complex.conj_tsum]
  apply tsum_congr
  intro n
  simp [term]

theorem raw_conj (m : ℕ) (z : ℂ) : raw m (conj z) = conj (raw m z) := by
  simp only [raw,map_sum,map_mul,Complex.conj_ofReal,polylog_conj,correction,Complex.norm_conj]

theorem raw_real {m : ℕ} {z : ℂ} (h : conj z = z) (ho : Odd m) :
    raw m z = (zagier m z : ℂ) := by
  rw [zagier_raw,component,if_neg (Nat.not_even_iff_odd.mpr ho)]
  exact (Complex.conj_eq_iff_re.mp ((raw_conj m z).symm.trans (by rw [h]))).symm

theorem projection_raw (m : ℕ) (z : ℂ) :
    projection m * raw m z +
      (if Odd m then projection m else -projection m) * raw m (conj z) =
        (zagier m z : ℂ) := by
  rw [raw_conj,zagier_raw,component]
  by_cases h : Odd m
  · rw [if_pos h,if_neg (Nat.not_even_iff_odd.mpr h),projection,if_pos h,
      Complex.re_eq_add_conj,div_eq_inv_mul,mul_add]
  · rw [if_neg h,if_pos (Nat.not_odd_iff_even.mp h),projection,if_neg h,
      Complex.im_eq_sub_conj,div_eq_inv_mul,mul_sub,neg_mul,sub_eq_add_neg]

theorem complex_correction (n : ℕ) (z : ℂ) :
    (correction n z : ℂ) = correctionWeight n * (Real.log ‖z‖ : ℂ)^n := by
  rw [correction_eq,correctionWeight]
  push_cast
  rfl

theorem reverse_sum {N : ℕ} (r : Fin N) (f : ℕ → ℂ) :
    ∑ j ∈ range (r.val+2), f j =
      f 0 + ∑ l : Fin (N+1), if l.val ≤ r.val then f (r.val+1-l.val) else 0 := by
  rw [← sum_range_reflect f, sum_range_succ, show r.val + 2 - 1 = r.val + 1 by omega, Nat.sub_self, add_comm]
  rw [Fin.sum_univ_eq_sum_range (fun l => if l ≤ r.val then f (r.val+1-l) else 0)]
  congr 1
  rw [← sum_filter]
  have he : (range (N+1)).filter (fun l => l ≤ r.val) = range (r.val+1) := by
    ext i
    simp only [mem_filter,mem_range]
    omega
  rw [he]

theorem raw_expansion {N : ℕ} (r : Fin N) (z : ℂ) :
    raw (r.val+2) z = polylog (r.val+2) z + ∑ l : Fin (N+1), if l.val ≤ r.val then
      correctionWeight (r.val+1-l.val) * (Real.log ‖z‖ : ℂ)^(r.val+1-l.val) *
        polylog (l.val+1) z else 0 := by
  rw [raw,reverse_sum r]
  have hzero : correction 0 z = 1 := by simp [correction_eq]
  rw [hzero,Complex.ofReal_one,Nat.sub_zero,one_mul]
  congr 1
  refine sum_congr rfl fun l _ => ?_
  split
  · rename_i hl
    rw [complex_correction,show r.val+2-(r.val+1-l.val) = l.val+1 by omega]
  · rfl

end SlicePolylog
#print axioms SlicePolylog.raw_conj
#print axioms SlicePolylog.raw_real
#print axioms SlicePolylog.projection_raw
#print axioms SlicePolylog.raw_expansion
