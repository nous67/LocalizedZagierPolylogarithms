import PaperScales
import ConditionedProduct

/-! Construct the free-block hypotheses after an arbitrary prescription.
All positions have their own alphabets and one-position tests. -/

noncomputable section
open NumberField Finset
open scoped Classical
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 250000
namespace ArithmeticLocalization.Condition
open Frequency
variable {F I : Type} [Field F] [NumberField F] [Fintype I]

namespace System
open Factors
variable {b X H T E : ℝ} {K n r : ℕ} {a : 𝓞 F}

theorem realize (u : System I F) (p : I → Prop) (w : u.Samples) (t : ∀ i, u.A i → ℝ)
    (h : Scales (Module.finrank ℚ F) K n r b X H T)
    (hi : Fintype.card I = r) (hc : Fintype.card (Subtype p) ≤ 2*n)
    (ha : BoxScale a b H) (hz : ∀ i, BoxScale (u.z i (w i)) b T)
    (hl : Laws (u.weighted t) b T (Real.log X) E) :
    Nonempty (Factors.Free ((u.block p w).test (u.mask p w t)) (a * (u.block p w).fixed)
      K r (H*T^r) X T (b^(2*n+1)) E) := by
  let s := Fintype.card (Subtype p)
  let k := Fintype.card {i // ¬p i}
  have H₁ : s+k = r := by
    dsimp only [s,k]
    rw [Fintype.card_subtype_compl, Nat.add_sub_of_le
      (Fintype.card_le_of_injective (Subtype.val : Subtype p → I) Subtype.val_injective),hi]
  have hh : BoxScale (a * (u.block p w).fixed) (b^(2*n+1)) (H*T^s) :=
    freeze ha h.hb h.ht h.hp (fun i : Subtype p => u.z i.val (w i.val))
      (fun i => hz i.val) hc
  obtain ⟨hbal,hsize⟩ := frozen_bounds hh (one_le_pow₀ h.hb) h.ht h.hp H₁ hc h.frozen
  have hsub := hl.restrict (fun i => ¬p i)
  have hs : b ≤ b^(2*n+1) := by
    simpa only [pow_one] using pow_le_pow_right₀ h.hb (show 1 ≤ 2*n+1 by omega)
  have h₀ := h.positions
  change s ≤ 2*n at hc
  have hlower : 3*shortLength K ≤ k := by omega
  refine ⟨⟨{i // ¬p i}, Factors.sub (u.weighted t) (fun i => ¬p i), ?_,
    u.representation p w t, hlower, show k ≤ r by omega, hbal, hsize⟩⟩
  exact ⟨hsub.separate,fun i x σ => (hsub.box i x σ).trans
    (mul_le_mul_of_nonneg_right hs (zero_le_one.trans h.ht)),hsub.atoms⟩

end System
end ArithmeticLocalization.Condition
#print axioms ArithmeticLocalization.Condition.System.realize
