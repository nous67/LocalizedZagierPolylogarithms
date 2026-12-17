import DrawSplit
import LocalAtomScales

/-! The analytic information about a free block needed for (30) is
positionwise. No hypotheses on its product distribution occur here. -/

noncomputable section
open NumberField Finset Real Filter WeightFive.FourierCount
open scoped Classical
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
namespace ArithmeticLocalization.Frequency.Factors
variable {F I : Type} [Field F] [NumberField F] [Fintype I]

open Inverse
variable {D : I → Draw F} {b T L E : ℝ} {r : ℕ}

structure Laws (D : I → Draw F) (b T L E : ℝ) : Prop where
  separate : Apart D
  box : ∀ i, Box (D i) (b*T)
  atoms : ∀ i, IdealAtom (D i) (L^E/T^Module.finrank ℚ F)

omit [Fintype I] in
theorem Laws.restrict (h : Laws D b T L E) (p : I → Prop) : Laws (sub D p) b T L E :=
  ⟨h.separate.sub p, fun i => h.box i.val, fun i => h.atoms i.val⟩

theorem Laws.short (h : Laws D b T L E) (hb : 1 ≤ b) (ht : 1 ≤ T)
    (hk : Fintype.card I ≤ r) :
    Box (product D) (radius F b r / 2 * T^Fintype.card I) := by
  intro x σ
  change ‖σ (algebraMap (𝓞 F) F (∏ i, (D i).m (x i)))‖ ≤ _
  rw [map_prod,map_prod,norm_prod]
  refine (prod_le_prod (fun _ _ => norm_nonneg _) (fun i _ => h.box i (x i) σ)).trans ?_
  rw [prod_const,card_univ,mul_pow]
  exact mul_le_mul_of_nonneg_right ((pow_le_pow_right₀ hb hk).trans
    ((le_div_iff₀ (by norm_num : (0:ℝ)<2)).mpr (by linarith [(radius_large F hb r).2.1])))
    (pow_nonneg (zero_le_one.trans ht) _)

theorem Laws.pair (h : Laws D b T L E) (hb : 1 ≤ b) (ht : 1 ≤ T)
    (hl : 1 ≤ L) (hk : Fintype.card I ≤ r) (p : I → Prop) :
    let u := Fintype.card (Subtype p)
    let v := Fintype.card {i // ¬p i}
    Pair (product (sub D p)) (product (sub D (fun i => ¬p i)))
      (T^u) (T^v) (gain L E u) (gain L E v) (radius F b r) := by
  intro u v
  have hl' := zero_lt_one.trans_le hl
  have h₁ := h.restrict p
  have h₂ := h.restrict (fun i => ¬p i)
  have hu : u ≤ r := (Fintype.card_le_of_injective Subtype.val Subtype.val_injective).trans hk
  have hv : v ≤ r := (Fintype.card_le_of_injective Subtype.val Subtype.val_injective).trans hk
  refine ⟨?_, h₂.short hb ht hv, ?_, ?_, by unfold gain; positivity, by unfold gain; positivity⟩
  · intro x σ
    exact (h₁.short hb ht hu x σ).trans (mul_le_mul_of_nonneg_right
      (by linarith [(radius_large F hb r).1]) (pow_nonneg (zero_le_one.trans ht) _))
  · rw [← atom_power]
    exact atom h₁.separate h₁.atoms
  · rw [← atom_power]
    exact atom h₂.separate h₂.atoms

end ArithmeticLocalization.Frequency.Factors
#print axioms ArithmeticLocalization.Frequency.Factors.Laws.pair
