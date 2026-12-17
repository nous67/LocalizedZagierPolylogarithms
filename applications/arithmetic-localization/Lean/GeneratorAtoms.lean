import SeparatedAtoms
import GeneratorBound

/-! The fixed box constant for generator classes. This avoids any
dependence on the number of divisors of a product. -/

noncomputable section
open NumberField Finset Real Filter WeightFive.FourierCount
open scoped Classical
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
namespace ArithmeticLocalization.Frequency.Factors
variable {F I : Type} [Field F] [NumberField F] [Fintype I]

variable {x : Draw F} {a b T P : ℝ}

def generators (F : Type) [Field F] [NumberField F] (a b : ℝ) : ℝ :=
  (TileWindow.centers F (b/a) 1 1).card

theorem generator_mass (ha : 0 < a) (hb : 0 ≤ b) (ht : 0 < T)
    (hbox : ∀ i, ∀ σ : F →+* ℂ, a*T ≤ ‖σ (algebraMap (𝓞 F) F (x.m i))‖ ∧
      ‖σ (algebraMap (𝓞 F) F (x.m i))‖ ≤ b*T)
    (hin : Function.Injective x.m) (hm : (∑ i, ‖x.w i‖) ≤ 1)
    (hn : 0 ≤ P) (hp : ∀ i, ‖x.w i‖ ≤ P) :
    IdealAtom x (generators F a b * P) := by
  refine ⟨hm, ?_⟩
  intro J
  let S := univ.filter fun i => Ideal.span {x.m i} = J
  let A := univ.image x.m
  have h := GeneratorBound.count A ha hb ht (fun z hz => by
    obtain ⟨i,_,rfl⟩ := mem_image.mp hz
    exact hbox i) J
  have hs : (S.card : ℝ) ≤ generators F a b := by
    apply Nat.cast_le.mpr
    refine le_trans (card_le_card_of_injOn x.m ?_ hin.injOn) h
    intro i hi
    exact mem_filter.mpr ⟨mem_image_of_mem x.m (mem_univ i), (mem_filter.mp hi).2⟩
  refine (sum_le_card_nsmul _ _ P (fun i _ => hp i)).trans ?_
  rw [nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right hs hn

end ArithmeticLocalization.Frequency.Factors
#print axioms ArithmeticLocalization.Frequency.Factors.generator_mass
