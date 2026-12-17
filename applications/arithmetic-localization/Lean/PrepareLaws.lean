import CorrectedLaw

/-! The coloring and normalization part of Proposition 5.1. The
uncolored candidate weights are common to all positions. -/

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


theorem prepare (F C : Type) [Field F] [NumberField F] [Fintype C] [Nonempty C]
    [DecidableEq C] (a b : ℝ) (ha : 0 < a) (hb : 0 ≤ b) (m : ℕ) :
    ∀ᶠ X : ℝ in atTop, ∀ (T : ℝ) (S : Finset (𝓞 F)) (w : S → ℝ), Candidates X T b S w →
      T^Module.finrank ℚ F ≤ X^2 →
      (∀ x ∈ S, ∀ σ : F →+* ℂ, a*T ≤ ‖σ (algebraMap (𝓞 F) F x)‖) →
      |(∑ x, w x)-1| ≤ 1/4 →
      ∀ g : S → Axis F → ℝ, ∃ c : Palette F X → C, Prepared a b T X m S w g c := by
  filter_upwards [all_tests F C b hb m, tendsto_log_atTop.eventually (eventually_ge_atTop 1),
    tendsto_log_atTop.eventually (eventually_ge_atTop (2*Factors.generators F a b)),
    (Euler.sqrt_grows.comp tendsto_log_atTop).eventually (eventually_ge_atTop (8*log 4))]
    with X h₀ hl hg he T S w h ht hbox hm g
  obtain ⟨c,hc⟩ := h₀ T S w h ht g
  refine ⟨c,h,ha,hbox,hm,?_,hl,hg.trans (by nlinarith),hc⟩
  change 8*log 4 ≤ √(log X) at he
  rw [tolerance,exp_neg,one_div]
  have h₁ : (4:ℝ) ≤ exp (√(log X) / 8) := (log_le_iff_le_exp (by norm_num)).mp (by linarith)
  simpa only [one_div] using one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 4) h₁

theorem Prepared.box_error (h : Prepared a b T X m S w g c) (i : C)
    (s : Finset S) (hs : IsBox g s) (χ : Character F (X^m)) :
    ‖eval (law (corrected w c i)) (fun x => test s χ x.val) - eval w (test s χ)‖ ≤
      |(∑ x, w x)-1| + 2*tolerance (log X) := by
  apply h.error i _ (h.good i s hs χ).le
  intro x
  unfold test
  split
  · exact character_le _ _
  · simp

end ArithmeticLocalization.Assignment
#print axioms ArithmeticLocalization.Assignment.prepare
#print axioms ArithmeticLocalization.Assignment.Prepared.box_error
