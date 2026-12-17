import BoxTransfer

/-! A single normalization after all the cells have been combined.
The initial mass error occurs only once. -/

noncomputable section
open Finset Real Function Filter NumberField SingularProduct
open scoped Classical BigOperators
set_option maxHeartbeats 1600000
namespace ArithmeticLocalization.Assignment
open ArithmeticLocalization.Frequency ColorVariance
variable {F C : Type} [Field F] [NumberField F] [Fintype C] [Nonempty C] [DecidableEq C]
    {X T b : ℝ} {S : Finset (𝓞 F)} {w : S → ℝ}
open WeightFive.FourierCount
variable {m : ℕ} {g : S → Axis F → ℝ} {c : Palette F X → C} {a : ℝ}


theorem Prepared.transfer {J : Type} [Fintype J] (h : Prepared a b T X m S w g c)
    (i : C) (χ : Character F (X^m)) (j : S → J) (u : J → ℂ)
    (hj : ∀ k, IsBox g (piece j k)) (hu : ∀ k, ‖u k‖ ≤ 1)
    {δ : ℝ} (hd : 0 ≤ δ) {f : S → ℂ} (hf : ∀ x, ‖f x‖ ≤ 1)
    (hs : ∀ x, ‖f x-u (j x)‖ ≤ δ) :
    ‖eval (law (corrected w c i)) (fun x => twisted χ f x.val) - eval w (twisted χ f)‖ ≤
      |(∑ x, w x)-1| + 4*δ + ((Fintype.card J:ℝ)+1)*tolerance (log X) := by
  let v := corrected w c i
  have ht : |(∑ x, v x) - ∑ x, w x| ≤ tolerance (log X) := (h.good.total i).le
  have hm : (∑ x, v x) ≤ 2 := by
    linarith [(abs_le.mp ht).2,(abs_le.mp h.near).2,h.tol]
  have hr : |(∑ x, v x)-1| ≤ |(∑ x, w x)-1| + tolerance (log X) :=
    (abs_sub_le _ (∑ x, w x) _).trans (by rw [add_comm];exact add_le_add le_rfl ht)
  have hn : ∀ x, ‖twisted χ f x‖ ≤ 1 := fun x => by
    rw [twisted,norm_mul]
    exact mul_le_one₀ (hf _) (norm_nonneg _) (character_le _ _)
  have h₁ := (normalize_error v (h.nonneg i) (h.pos i) hn).trans hr
  have h₂ := step_error v (h.nonneg i) hm χ f (u ∘ j) hd hs
  have h₃ := h.good.step i χ j u hj hu
  have h₄ := step_error w h.input.nonneg h.input.mass χ f (u ∘ j) hd hs
  rw [norm_sub_rev] at h₄
  refine (norm_sub_le_norm_sub_add_norm_sub _ (eval v (twisted χ f)) _).trans ?_
  refine (add_le_add h₁ ((norm_sub_le_norm_sub_add_norm_sub _
    (eval v (twisted χ (u ∘ j))) _).trans (add_le_add h₂
      ((norm_sub_le_norm_sub_add_norm_sub _ (eval w (twisted χ (u ∘ j))) _).trans
        (add_le_add h₃ h₄))))).trans_eq ?_
  ring

end ArithmeticLocalization.Assignment
#print axioms ArithmeticLocalization.Assignment.Prepared.transfer
