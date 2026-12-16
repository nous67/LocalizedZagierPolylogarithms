import CanonicalArcs
import HeightIntegral

/-! Real trace-dual change of coordinates for the majorant used in
the actual torus integral. No choice of Haar normalization affects
integrability. -/
noncomputable section
open Filter Finset NumberField Real TorusExact TraceLift
open scoped Classical Topology
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 220000
namespace ArithmeticLocalization.Frequency.Canonical
variable {F : Type} [Field F] [NumberField F] {L Y : ℝ} {e : MainData.Coeff F}
    {q : Ideal (𝓞 F)} {b : Space F}

open WeightFive.FourierCount InfinitePlace MeasureTheory Archimedean
open NumberField.mixedEmbedding

def toPlaces (F : Type) [Field F] [NumberField F] : Space F →ₗ[ℝ] mixedSpace F where
  toFun v := ∑ i, v i • mixedEmbedding F (dualBasis F i)
  map_add' := by intros; simp only [Pi.add_apply, add_smul, sum_add_distrib]
  map_smul' := by intros; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
    smul_sum, smul_smul]

theorem real_part (b : Space F) (v : {v : InfinitePlace F // IsReal v}) :
    ((toPlaces F b).1 v : ℂ) = TraceLift.lift F b v.val := by
  simp [toPlaces, TraceLift.lift, Prod.fst_sum, sum_apply, embedding_of_isReal_apply]

theorem complex_part (b : Space F) (v : {v : InfinitePlace F // IsComplex v}) :
    (toPlaces F b).2 v = TraceLift.lift F b v.val := by
  simp [toPlaces, TraceLift.lift, Prod.snd_sum, sum_apply, Complex.real_smul]

theorem inj (F : Type) [Field F] [NumberField F] : Function.Injective (toPlaces F) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro b hb
  have he : TraceLift.lift F b = 0 := by
    funext v
    rcases v.isReal_or_isComplex with h|h
    · simpa [hb] using (real_part b ⟨v,h⟩).symm
    · simpa [hb] using (complex_part b ⟨v,h⟩).symm
  have hn := lower F b
  rw [he, norm_zero, mul_zero] at hn
  exact norm_le_zero_iff.mp hn

def change (F : Type) [Field F] [NumberField F] : Space F ≃L[ℝ] mixedSpace F :=
  (LinearEquiv.ofInjectiveOfFinrankEq (toPlaces F) (inj F) (by
    rw [Module.finrank_pi, mixedEmbedding.finrank]
    change Fintype.card (Axis F) = _
    rw [← Module.finrank_eq_card_chooseBasisIndex, RingOfIntegers.rank])).toContinuousLinearEquiv

theorem height_eq (b : Space F) :
    height (change F b) = ArcHeight.volume F b := by
  change height (toPlaces F b) = _
  have hr (v : {v : InfinitePlace F // IsReal v}) :
      ‖(toPlaces F b).1 v‖ = ‖TraceLift.lift F b v.val‖ := by
    rw [← real_part b v, Complex.norm_real]
  rw [ArcHeight.volume, prod_eq_prod_mul_prod]
  simp only [height, hr, complex_part, mult_isReal, mult_isComplex, pow_one]

theorem integrable (F : Type) [Field F] [NumberField F] (C : ℝ) :
    Integrable (fun b : Space F => (C * ArcHeight.volume F b ^ (-(1:ℝ) / 2))^3) := by
  simpa only [height_eq] using cube (μ := volume) (change F) C

end ArithmeticLocalization.Frequency.Canonical
#print axioms ArithmeticLocalization.Frequency.Canonical.integrable
