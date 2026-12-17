import Resample

/-! Bounded differences for a uniform random coloring, via finite
averages. The estimate applies to an arbitrary real observable. -/

noncomputable section
open Finset Real Function
open scoped Classical BigOperators
set_option maxHeartbeats 1600000
namespace ArithmeticLocalization.Assignment
variable {P C : Type} [Fintype P] [DecidableEq P] [Fintype C] [Nonempty C]

variable {f : (P → C) → ℝ} {s : Finset P} {b : P → ℝ}

theorem moment (t : ℝ) (hb : ∀ i, 0 ≤ b i) (hf : Changes f b) (hs : Uses f s) :
    (𝔼 x, exp (t*f x)) ≤ exp (t * (𝔼 x, f x) + t^2/2 * ∑ i ∈ s, (b i)^2) := by
  induction s using Finset.induction_on generalizing f with
  | empty =>
    let x := fun _ : P => Classical.arbitrary C
    have he (y : P → C) := hs y x (by simp)
    simp only [he,Fintype.expect_const,sum_empty,mul_zero,add_zero,le_refl]
  | @insert i s hi ih =>
    rw [← invariant i (fun x => exp (t*f x))]
    refine (expect_le_expect (fun x _ => hf.step hb i x t)).trans ?_
    rw [← expect_mul]
    refine (mul_le_mul_of_nonneg_right (ih (hf.avg i) hs.avg) (exp_pos _).le).trans_eq ?_
    rw [invariant,← exp_add,sum_insert hi]
    congr 1
    ring

theorem centered_moment (t : ℝ) (hb : ∀ i, 0 ≤ b i) (hf : Changes f b) :
    (𝔼 x, exp (t*(f x - 𝔼 y, f y))) ≤ exp (t^2/2 * ∑ i, (b i)^2) := by
  let m := 𝔼 y, f y
  have hs : Uses f univ := fun x y h => congrArg f (funext fun i => h i (mem_univ i))
  have he (x : P → C) : exp (t * (f x - m)) = exp (t*f x) * exp (-(t*m)) := by
    rw [← exp_add]; congr 1; ring
  change (𝔼 x, exp (t * (f x - m))) ≤ _
  simp_rw [he,← expect_mul]
  refine (mul_le_mul_of_nonneg_right (moment t hb hf hs) (exp_pos _).le).trans_eq ?_
  rw [← exp_add]
  dsimp [m]
  congr 1
  ring

end ArithmeticLocalization.Assignment
#print axioms ArithmeticLocalization.Assignment.moment
#print axioms ArithmeticLocalization.Assignment.centered_moment
