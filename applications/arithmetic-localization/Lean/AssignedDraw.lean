import CorrectedLaw
import PositionBounds

/-! The candidate law has the precise product atom exponent used
in §6. Tests are applied after the single assignment has been fixed. -/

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

open Factors

def draw (w : S → ℝ) (c : Palette F X → C) (f : C → S → ℂ) (i : C) : Draw F where
  ι := ↥(alphabet (corrected w c i))
  m x := x.val.val
  w x := (law (corrected w c i) x:ℂ) * f i x.val

omit [Nonempty C] in
theorem Prepared.weight (h : Prepared a b T X m S w g c)
    {f : C → S → ℂ} (hf : ∀ i x, ‖f i x‖ ≤ 1) (i : C)
    (x : ↥(alphabet (corrected w c i))) :
    ‖(draw w c f i).w x‖ ≤ law (corrected w c i) x := by
  have hp := positive _ (h.pos i) x
  change ‖(law (corrected w c i) x : ℂ) * f i x.val‖ ≤ _
  rw [norm_mul,Complex.norm_real,norm_eq_abs,abs_of_pos hp]
  exact mul_le_of_le_one_right hp.le (hf i _)

theorem Prepared.laws (h : Prepared a b T X m S w g c)
    {f : C → S → ℂ} (hf : ∀ i x, ‖f i x‖ ≤ 1) :
    Laws (draw w c f) b T (log X) (loss C) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i j hij x y
    exact h.input.separation c hij x.val y.val (mem_filter.mp x.property).2 (mem_filter.mp y.property).2
  · intro i x
    exact h.input.box x.val.val x.val.property
  intro i
  have ht := h.input.scale
  have hl := zero_lt_one.trans_le h.logLower
  have hI : Injective (draw w c f i).m :=
    fun _ _ he => Subtype.ext (Subtype.ext he)
  have hm : ∑ x, ‖(draw w c f i).w x‖ ≤ 1 :=
    (sum_le_sum (fun x _ => h.weight hf i x)).trans_eq (prob _ (h.nonneg i) (h.pos i))
  have h₁ := generator_mass h.small h.input.radius ht
    (x := draw w c f i)
    (fun x σ => ⟨h.lower _ x.val.property σ,h.input.box _ x.val.property σ⟩)
    hI hm (by positivity : 0 ≤ 2 * (log X * (log X)^correction C)/T^Module.finrank ℚ F)
    (fun x => (h.weight hf i x).trans (h.atom i x))
  refine ⟨h₁.1,fun J => (h₁.2 J).trans ?_⟩
  rw [← mul_div_assoc,← mul_assoc (Factors.generators F a b),mul_comm (Factors.generators F a b) 2]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  refine (mul_le_mul_of_nonneg_right h.generators (by positivity :
    0 ≤ log X * (log X)^correction C)).trans_eq ?_
  rw [loss,rpow_add hl]
  norm_num
  ring

end ArithmeticLocalization.Assignment
#print axioms ArithmeticLocalization.Assignment.Prepared.laws
