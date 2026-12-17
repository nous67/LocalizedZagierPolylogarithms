import BoxAssignment

/-! Normalize a finite nonnegative vector on its positive support.
Neither equal supports nor injectivity of a common enumeration is
needed across different positions. -/
noncomputable section
open Finset Real
open scoped Classical
set_option maxHeartbeats 1500000
namespace ArithmeticLocalization.Assignment
variable {U : Type} [Fintype U]

def alphabet (u : U → ℝ) := univ.filter fun x => 0 < u x

def law (u : U → ℝ) (x : ↥(alphabet u)) := u x.val / ∑ y, u y

theorem positive (u : U → ℝ) (hu : 0 < ∑ y, u y) (x : ↥(alphabet u)) : 0 < law u x :=
  div_pos (mem_filter.mp x.property).2 hu

theorem discard_zero (u : U → ℝ) (hn : ∀ x, 0 ≤ u x)
    {M : Type} [AddCommMonoid M] (v : U → M) (h : ∀ x, u x = 0 → v x = 0) :
    (∑ x : ↥(alphabet u), v x.val) = ∑ x, v x := by
  rw [sum_coe_sort]
  exact sum_subset (subset_univ _) (fun x _ hx => h x (le_antisymm
    (le_of_not_gt fun hp => hx (mem_filter.mpr ⟨mem_univ _,hp⟩)) (hn x)))

theorem prob (u : U → ℝ) (hn : ∀ x, 0 ≤ u x) (hu : 0 < ∑ y, u y) :
    ∑ x, law u x = 1 := by
  unfold law
  rw [← sum_div,discard_zero u hn u (by simp),div_self hu.ne']

theorem unscale (u : U → ℝ) (hn : ∀ x, 0 ≤ u x) (hu : 0 < ∑ y, u y) (f : U → ℂ) :
    eval u f = (↑(∑ y, u y) : ℂ) * eval (law u) (fun x => f x.val) := by
  unfold eval
  rw [← discard_zero u hn _ (fun x h => by simp [h]), mul_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [law,Complex.ofReal_div,← mul_assoc,mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hu.ne')]

theorem norm_eval (v : U → ℝ) (hn : ∀ x, 0 ≤ v x) (ht : ∑ x, v x = 1)
    {f : U → ℂ} (hf : ∀ x, ‖f x‖ ≤ 1) :
    ‖eval v f‖ ≤ 1 := by
  refine (norm_sum_le _ _).trans ((sum_le_sum ?_).trans ht.le)
  intro i _
  rw [norm_mul,Complex.norm_real,norm_eq_abs,abs_of_nonneg (hn i)]
  exact mul_le_of_le_one_right (hn i) (hf i)

theorem normalize_error (u : U → ℝ) (hn : ∀ x, 0 ≤ u x) (hu : 0 < ∑ y, u y)
    {f : U → ℂ} (hf : ∀ x, ‖f x‖ ≤ 1) :
    ‖eval (law u) (fun x => f x.val) - eval u f‖ ≤ |(∑ y, u y)-1| := by
  have he := norm_eval (law u) (fun x => (positive u hu x).le) (prob u hn hu)
    (f := fun x => f x.val) (fun x => hf _)
  rw [unscale u hn hu,norm_sub_rev,← sub_one_mul,norm_mul]
  refine (mul_le_of_le_one_right (norm_nonneg _) he).trans_eq ?_
  rw [← Complex.ofReal_one,← Complex.ofReal_sub,Complex.norm_real,norm_eq_abs]

end ArithmeticLocalization.Assignment
#print axioms ArithmeticLocalization.Assignment.prob
#print axioms ArithmeticLocalization.Assignment.normalize_error
