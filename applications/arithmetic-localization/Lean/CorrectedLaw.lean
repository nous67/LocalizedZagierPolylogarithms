import PositiveLaw
import GeneratorAtoms

/-! Uniform prime assignment with total mass, positivity and the
one-position upper bound of Proposition 5.1. -/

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

abbrev corrected (w : S → ℝ) (c : Palette F X → C) (i : C) := kept (factors X) w c i

def loss (C : Type) [Fintype C] := 3 + correction C

structure Prepared (a b T X : ℝ) (m : ℕ) (S : Finset (𝓞 F)) (w : S → ℝ)
    (g : S → Axis F → ℝ) (c : Palette F X → C) : Prop where
  input : Candidates X T b S w
  small : 0 < a
  lower : ∀ x ∈ S, ∀ σ : F →+* ℂ, a*T ≤ ‖σ (algebraMap (𝓞 F) F x)‖
  near : |(∑ x, w x)-1| ≤ 1/4
  tol : tolerance (log X) ≤ 1/4
  logLower : 1 ≤ Real.log X
  generators : 2*Factors.generators F a b ≤ (Real.log X)^2
  good : Accurate g m w X c

variable (h : Prepared a b T X m S w g c)
include h

omit [Nonempty C] in
theorem Prepared.half (i : C) : 1/2 ≤ ∑ x, corrected w c i x := by
  have h₁ := (abs_lt.mp (h.good.total i)).1
  change -tolerance (log X) < (∑ x, corrected w c i x) - ∑ x, w x at h₁
  linarith [(abs_le.mp h.near).1,h.tol]

omit [Nonempty C] in
theorem Prepared.pos (i : C) : 0 < ∑ x, corrected w c i x :=
  lt_of_lt_of_le (by norm_num) (h.half i)

theorem Prepared.nonneg (i : C) (x : S) : 0 ≤ corrected w c i x :=
  (bounds _ w c i h.input.nonneg
    (fun y => corr_bound (zero_lt_one.trans_le h.logLower) (h.input.arity y)) x).1

theorem Prepared.atom (i : C) (x : ↥(alphabet (corrected w c i))) :
    law (corrected w c i) x ≤ 2 * (log X * (log X)^correction C)/T^Module.finrank ℚ F := by
  have h₁ := zero_lt_one.trans_le h.logLower
  have h₂ := h.input.scale
  have h₃ := (bounds _ w c i h.input.nonneg (fun y => corr_bound h₁ (h.input.arity y)) x.val).2
  let d := Module.finrank ℚ F
  apply (div_le_iff₀ (h.pos i)).mpr
  calc
    _ ≤ log X / T^d * (log X)^correction C :=
      h₃.trans (mul_le_mul_of_nonneg_right (h.input.atom x.val) (by positivity))
    _ = (2 * (log X * (log X)^correction C)/T^d) * (1/2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (h.half i) (by positivity)

theorem Prepared.error (i : C) {f : S → ℂ} (hf : ∀ x, ‖f x‖ ≤ 1)
    (he : ‖eval (corrected w c i) f - eval w f‖ ≤ tolerance (log X)) :
    ‖eval (law (corrected w c i)) (fun x => f x.val) - eval w f‖ ≤
      |(∑ x, w x)-1| + 2*tolerance (log X) := by
  refine (norm_sub_le_norm_sub_add_norm_sub _ (eval (corrected w c i) f) _).trans ?_
  refine (add_le_add (normalize_error _ (h.nonneg i) (h.pos i) hf) he).trans ?_
  have ht : |(∑ x, corrected w c i x) - ∑ x, w x| ≤ tolerance (log X) :=
    (h.good.total i).le
  have hh := abs_sub_le (∑ x, corrected w c i x) (∑ x, w x) 1
  linarith


end ArithmeticLocalization.Assignment
#print axioms ArithmeticLocalization.Assignment.Prepared.atom
#print axioms ArithmeticLocalization.Assignment.Prepared.error
