import GoncharovKRSPhase
import GoncharovKRSRev
import GoncharovArithmeticReduction

/-!
# Normalization of the classical-symbol evaluation in KRS §7.1.2

The input is the explicit complex expansion on the open unit disc,
written with one nonzero real scale per weight. The equality of
integrals with this expansion is external. We prove that the entire
expansion, including its complex phase, gives the normalized symbol
values used by the arithmetic reduction.
-/
noncomputable section
open scoped Classical
open Finset PeriodCriterion
namespace GoncharovPeriod.KRS
set_option maxHeartbeats 3200000

/-- In even weight the single-valued function is imaginary valued in
this convention. The Lean series records its imaginary coordinate. -/
def projected (m : ℕ) (z : ℂ) : ℂ := phase m * (zagier m z : ℂ)

def sharp (n : ℕ) (z : ℂ) : ℂ :=
  ((4:ℂ) / 4^n) * ∑ j ∈ range (n-1), if Even j then
    (Nat.choose (2*n-j-3) (n-1) : ℂ) * 2^(j+1) / ((j+1).factorial : ℂ) *
      projected (n-j) z * (Real.log ‖z‖ : ℂ)^j else 0

def expansion (n : ℕ) (a : ℝ) (z : ℂ) : ℂ :=
  (a:ℂ) * (2 * (Real.pi:ℂ) * Complex.I)^(n-1) * sharp n z

theorem sharp_eq (n : ℕ) (z : ℂ) :
    sharp n z = ((4:ℂ) / 4^n) * (phase n * (unscaled n z : ℂ)) := by
  rw [sharp,unscaled,Complex.ofReal_sum]
  apply congrArg ((4:ℂ) / 4^n * ·)
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  by_cases he : Even j
  · rw [if_pos he,if_pos he,projected,phase_sub he (by have := mem_range.mp hj; omega)]
    push_cast
    ring
  · rw [if_neg he,if_neg he,Complex.ofReal_zero,mul_zero]

theorem expansion_eq (n : ℕ) (hn : 2 ≤ n) (a : ℝ) (z : ℂ) :
    expansion n a z = lead n a * (normalized n z : ℂ) := by
  rw [expansion,sharp_eq,unscaled_eq n hn,lead]
  push_cast
  ring

theorem coordinate {n : ℕ} (hn : 2 ≤ n) {a : ℝ} (ha : a ≠ 0) {z : ℂ} {y : ℝ}
    (h : (y : ℂ) = expansion n a z) : (lead n a).re⁻¹ * y = normalized n z := by
  rw [expansion_eq n hn,← lead_real hn] at h
  have hy : y = (lead n a).re * normalized n z := by exact_mod_cast h
  rw [hy,inv_mul_cancel_left₀ (lead_re_ne_zero hn ha)]

end GoncharovPeriod.KRS

open Goncharov GoncharovPeriod GoncharovPeriod.KRS
namespace GoncharovCut.Presentation.Spec
set_option maxHeartbeats 3500000
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 800
set_option maxRecDepth 3200

variable (F : Type) [Field F] [NumberField F] (i : ℕ) (η : ℝ)
    (a : ℕ → ℝ) (p : Periods F)

def RawValues : Prop :=
  ∀ j, j ≤ i → a (j+2) ≠ 0 ∧ ∀ (x : Points F η) (σ : PeriodCriterion.Place F (j+2)),
    (p j ((formal F).letter (j+2) (by omega) (asUnit x)) σ : ℂ) =
      GoncharovPeriod.KRS.expansion (j+2) (a (j+2)) (σ.val.embedding x.val)

def rescale : Periods F := fun j => (lead (j+2) (a (j+2))).re⁻¹ • p j

theorem rescale_values (h : RawValues F i η a p) :
    SymbolValues F i η (rescale F a p) := by
  intro j hj x σ
  exact coordinate (by omega) (h j hj).1 ((h j hj).2 x σ)

theorem depth_from_expansion (hη : 0 < η) (h : RawValues F i η a p)
    (hb : PrimitiveBound F i) : Claim F i η := by
  apply depth_from_arithmetic F i η hη _ hb
  rw [functional_iff_relations,relationTest_iff]
  exact ⟨_,rescale_values F i η a p h⟩

end GoncharovCut.Presentation.Spec
#print axioms GoncharovPeriod.KRS.expansion_eq
#print axioms GoncharovPeriod.KRS.coordinate
#print axioms GoncharovCut.Presentation.Spec.rescale_values
#print axioms GoncharovCut.Presentation.Spec.depth_from_expansion
