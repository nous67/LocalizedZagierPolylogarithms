import CandidatePrimes

/-! One assignment for any polynomial number of bounded complex
tests. No concentration, tail estimate or generator count is assumed. -/

noncomputable section
open Finset Real Function Filter NumberField SingularProduct
open scoped Classical BigOperators
set_option maxHeartbeats 1600000
namespace ArithmeticLocalization.Assignment
open ArithmeticLocalization.Frequency ColorVariance
variable {F C : Type} [Field F] [NumberField F] [Fintype C] [Nonempty C] [DecidableEq C]
    {X T b : ℝ} {S : Finset (𝓞 F)} {w : S → ℝ}


theorem Candidates.card (h : Candidates X T b S w) (hx : 1 ≤ X)
    (hc : (4*b)^Module.finrank ℚ F ≤ X) (hs : T^Module.finrank ℚ F ≤ X^2) :
    (Fintype.card S : ℝ) ≤ X^3 := by
  rw [Fintype.card_coe]
  have ht := h.scale
  have hb := h.radius
  have hh := IdealPacking.coset_count (⊤ : Ideal (𝓞 F)) top_ne_bot
    (show 0 ≤ b*T by positivity) S (fun _ _ _ _ => Submodule.mem_top) h.box
  simp only [Ideal.absNorm_top,Nat.cast_one,mul_one] at hh
  refine hh.trans (max_le (one_le_pow₀ hx) ?_)
  rw [← mul_assoc,mul_pow]
  exact (mul_le_mul hc hs (by positivity) (zero_le_one.trans hx)).trans_eq (by ring)

theorem assign (F C : Type) [Field F] [NumberField F] [Fintype C] [Nonempty C] [DecidableEq C]
    (b A : ℝ) (hb : 0 ≤ b) :
    ∀ᶠ X : ℝ in atTop, ∀ (T : ℝ) (S : Finset (𝓞 F)) (w : S → ℝ), Candidates X T b S w →
      ∀ (J : Type) [Fintype J], (Fintype.card J:ℝ) ≤ X^A →
      ∀ (i : J → C) (f : J → S → ℂ), (∀ j x, ‖f j x‖ ≤ 1) →
      ∃ c : Palette F X → C, ∀ j,
        ‖eval (kept (factors X) w c (i j)) (f j) - eval w (f j)‖ < tolerance (log X) := by
  let H := (4*b)^Module.finrank ℚ F
  have hh : 0 ≤ H := by unfold H; positivity
  filter_upwards [capacity A,tendsto_log_atTop.eventually
    (variance_bound (correction C) H hh),tendsto_log_atTop.eventually (eventually_gt_atTop 0)]
    with X hc hv hl T S w h J _ hj i f hf
  exact complex_tests (factors X) w i f h.nonneg h.arity (h.multiples hl.le)
    (by unfold Euler.rough; positivity)
    (fun x => corr_bound hl (h.arity x)) (by positivity) (hv _ h.mass)
    (exp_pos _) hf (exp_pos _) (lt_of_le_of_lt (by gcongr) hc)

end ArithmeticLocalization.Assignment
#print axioms ArithmeticLocalization.Assignment.Candidates.card
#print axioms ArithmeticLocalization.Assignment.assign
