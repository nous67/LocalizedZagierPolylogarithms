import TestBudget

/-! One and the same coloring approximates every box sum, every
position and every character below X^m. The coordinate map is arbitrary. -/

noncomputable section
open Finset Real Function Filter NumberField SingularProduct
open scoped Classical BigOperators
set_option maxHeartbeats 1600000
namespace ArithmeticLocalization.Assignment
open ArithmeticLocalization.Frequency ColorVariance
variable {F C : Type} [Field F] [NumberField F] [Fintype C] [Nonempty C] [DecidableEq C]
    {X T b : ℝ} {S : Finset (𝓞 F)} {w : S → ℝ}

open WeightFive.FourierCount
attribute [local instance] listChars

theorem all_tests (F C : Type) [Field F] [NumberField F] [Fintype C] [Nonempty C]
    [DecidableEq C] (b : ℝ) (hb : 0 ≤ b) (m : ℕ) :
    ∀ᶠ X : ℝ in atTop, ∀ (T : ℝ) (S : Finset (𝓞 F)) (w : S → ℝ), Candidates X T b S w →
      T^Module.finrank ℚ F ≤ X^2 → ∀ g : S → Axis F → ℝ,
      ∃ c : Palette F X → C, Accurate g m w X c := by
  let d := Fintype.card (Axis F)
  filter_upwards [assign F C b (complexity d m) hb,eventually_ge_atTop 2,
    eventually_ge_atTop (Fintype.card C:ℝ),eventually_ge_atTop (TileIndex.zetaBound F),
    eventually_ge_atTop ((4*b)^Module.finrank ℚ F)] with X hp hx hc hz h₀ T S w h ht g
  let J := Tests F C S (Axis F) (X^m)
  let f (j : J) := test (rectangle g j.2.1) j.2.2
  have hj := tests F C S (Axis F) m hx hc hz (h.card (by linarith) h₀ ht)
  have hf (j : J) (x : S) : ‖f j x‖ ≤ 1 := by
    unfold f test
    split
    · exact character_le _ _
    · simp
  obtain ⟨c,hc'⟩ := hp T S w h J hj Prod.fst f hf
  refine ⟨c,?_⟩
  intro i s hs χ
  obtain ⟨r,rfl⟩ := encode hs
  exact hc' (i,r,χ)

variable {m : ℕ} {g : S → Axis F → ℝ} {c : Palette F X → C}

omit [Nonempty C] in
theorem Accurate.total (h : Accurate g m w X c) (i : C) :
    |(∑ x, kept (factors X) w c i x) - ∑ x, w x| < tolerance (log X) := by
  have he (a : S → ℝ) : eval a (test univ (none : Character F (X^m))) = (↑(∑ x, a x) : ℂ) := by
    simp [eval,test,character]
  have h₁ := h i univ (fun _ _ => mem_univ _) none
  rwa [he,he,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs] at h₁

end ArithmeticLocalization.Assignment
#print axioms ArithmeticLocalization.Assignment.all_tests
#print axioms ArithmeticLocalization.Assignment.Accurate.total
