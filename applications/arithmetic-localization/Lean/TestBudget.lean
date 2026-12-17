import AllCharacters
import FourierCount
import AssignPrimes

/-! A polynomial count for all colors, boxes and character tests.
The loose exponent makes the constants uniform in the candidate set. -/

noncomputable section
open Finset Real Function Filter NumberField SingularProduct
open scoped Classical BigOperators
set_option maxHeartbeats 1600000
namespace ArithmeticLocalization.Assignment
open ArithmeticLocalization.Frequency ColorVariance
variable {F C : Type} [Field F] [NumberField F] [Fintype C] [Nonempty C] [DecidableEq C]
    {X T b : ℝ} {S : Finset (𝓞 F)} {w : S → ℝ}

attribute [local instance] listChars

abbrev Tests (F C U I : Type) [Field F] [NumberField F] (R : ℝ) :=
  C × Rect I U × Character F R

def complexity (d m : ℕ) := 1 + ((3*d)*2+1) + (1+m*3+1)

theorem plus_one {Z : ℝ} (hx : 2 ≤ X) {k : ℕ} (h : Z ≤ X^k) : Z+1 ≤ X^(k+1) := by
  have h₁ : 1 ≤ X^k := one_le_pow₀ (by linarith)
  rw [pow_succ]
  nlinarith

theorem tests (F C U I : Type) [Field F] [NumberField F] [Fintype C] [Fintype U] [Fintype I]
    (m : ℕ) (hx : 2 ≤ X) (hc : (Fintype.card C:ℝ) ≤ X)
    (hz : TileIndex.zetaBound F ≤ X) (hu : (Fintype.card U:ℝ) ≤ X^3) :
    (Fintype.card (Tests F C U I (X^m)):ℝ) ≤ X^(complexity (Fintype.card I) m : ℝ) := by
  have hx' : 0 < X := by linarith
  have h₁ : (Fintype.card (Rect I U):ℝ) ≤ X^((3*Fintype.card I)*2+1) := by
    rw [rect_card,Nat.cast_add,Nat.cast_one,Nat.cast_pow,Nat.cast_pow]
    apply plus_one hx
    rw [pow_mul,pow_mul]
    gcongr
  have h₂ : (Fintype.card (Character F (X^m)):ℝ) ≤ X^(1+m*3+1) := by
    refine (characters F (by positivity)).trans (plus_one hx ?_)
    rw [pow_add,pow_one,pow_mul]
    exact mul_le_mul_of_nonneg_right hz (by positivity)
  unfold Tests
  rw [Fintype.card_prod,Fintype.card_prod,Nat.cast_mul,Nat.cast_mul,
    Real.rpow_natCast,complexity,pow_add,pow_add X 1,pow_one,mul_assoc]
  exact mul_le_mul hc (mul_le_mul h₁ h₂ (Nat.cast_nonneg _) (by positivity))
    (by positivity) hx'.le

def test (s : Finset S) (χ : Character F X) (x : S) :=
  if x ∈ s then character χ x.val else 0

def Accurate (g : S → (WeightFive.FourierCount.Axis F → ℝ)) (m : ℕ)
    (w : S → ℝ) (X : ℝ) (c : Palette F X → C) : Prop :=
  ∀ i, ∀ s, IsBox g s → ∀ χ : Character F (X^m),
    ‖eval (kept (factors X) w c i) (test s χ) - eval w (test s χ)‖ < tolerance (log X)

end ArithmeticLocalization.Assignment
#print axioms ArithmeticLocalization.Assignment.tests
