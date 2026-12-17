import CoordinateMoment

/-! Average just one prime assignment, preserving the overall mean,
and keeping all remaining coordinate change bounds. -/

noncomputable section
open Finset Real Function
open scoped Classical BigOperators
set_option maxHeartbeats 1600000
namespace ArithmeticLocalization.Assignment
variable {P C : Type} [Fintype P] [DecidableEq P] [Fintype C] [Nonempty C]

def avg (i : P) (f : (P → C) → ℝ) (x : P → C) :=
  𝔼 c, f (update x i c)

def Changes (f : (P → C) → ℝ) (b : P → ℝ) :=
  ∀ i x y, (∀ j, j ≠ i → x j = y j) → |f x - f y| ≤ b i

def Uses (f : (P → C) → ℝ) (s : Finset P) :=
  ∀ x y, (∀ i ∈ s, x i = y i) → f x = f y

theorem invariant (i : P) (f : (P → C) → ℝ) :
    (𝔼 x, avg i f x) = 𝔼 x, f x := by
  let r (a : (P → C) × C) := (update a.1 i a.2,a.1 i)
  have hr : Involutive r := by
    rintro ⟨x,c⟩
    simp [r, update_idem, update_eq_self]
  have h := Fintype.expect_equiv hr.toPerm (fun a => f (r a).1) (fun a => f a.1) (fun _ => rfl)
  rw [← univ_product_univ,expect_product,expect_product] at h
  simp only [Fintype.expect_const] at h
  exact h

variable {f : (P → C) → ℝ} {s : Finset P} {b : P → ℝ}
omit [Fintype P] in
theorem Changes.avg (h : Changes f b) (i : P) : Changes (Assignment.avg i f) b := by
  intro j x y he
  unfold Assignment.avg
  apply mean_bounds
  intro c
  apply h j (update x i c) (update y i c)
  intro k hk
  by_cases h₁ : k = i
  · subst_vars; rw [update_self, update_self]
  · simp only [update_of_ne h₁, he k hk]

omit [Fintype P] [Nonempty C] in
theorem Uses.avg {i : P} (h : Uses f (insert i s)) : Uses (Assignment.avg i f) s := by
  intro x y he
  unfold Assignment.avg
  refine expect_congr rfl fun c _ => h (update x i c) (update y i c) ?_
  intro j hj
  by_cases h₁ : j = i
  · subst_vars; rw [update_self, update_self]
  · simp only [update_of_ne h₁,he j ((mem_insert.mp hj).resolve_left h₁)]

omit [Fintype P] in
theorem Changes.step (h : Changes f b) (hb : ∀ i, 0 ≤ b i)
    (i : P) (x : P → C) (t : ℝ) :
    Assignment.avg i (fun y => exp (t * f y)) x ≤
      exp (t * Assignment.avg i f x) * exp ((t*b i)^2/2) := by
  exact single (fun c => f (update x i c)) (hb i)
    (fun u v => h i _ _ fun j hj => by simp only [update_of_ne hj]) t

end ArithmeticLocalization.Assignment
#print axioms ArithmeticLocalization.Assignment.invariant
#print axioms ArithmeticLocalization.Assignment.Changes.step
