import GoncharovRelations
import GoncharovSpecDegree

/-!
# A functional equation test before imposing specialization

Only finite linear combinations of the indicated classical symbols are
tested. An arbitrary higher correlator need never be evaluated. The witness
of a relation can be taken to be a single homogeneous family over F(t).
-/
noncomputable section
open scoped Classical TensorProduct
open GoncharovPeriod Goncharov
namespace GoncharovCut.Presentation.Spec
set_option maxHeartbeats 3700000
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 800
set_option maxRecDepth 3200

variable (F : Type) [Field F] [NumberField F] (i : ℕ) (η : ℝ)

def affineCombination (j : ℕ) : (Points F η →₀ ℚ) →ₗ[ℚ] A F :=
  Finsupp.linearCombination ℚ fun x : Points F η => (affine F).poly (j+2) (asUnit x)

theorem affineCombination_weight (j : ℕ) (c : Points F η →₀ ℚ) :
    affineCombination F η j c ∈ (affine F).weights (j+2) := by
  rw [affineCombination,Finsupp.linearCombination_apply,Finsupp.sum]
  exact Submodule.sum_mem _ fun x _ => Submodule.smul_mem _ _
    ((affine F).poly_mem _ (by omega) (asUnit x)).1

theorem project_combination (j : ℕ) (c : Points F η →₀ ℚ) :
    bar F (affineCombination F η j c) =
      (Finsupp.linearCombination ℚ (fun x : Points F η =>
        (formal F).letter (j+2) (by omega) (asUnit x)) c).val := by
  simp only [affineCombination,Finsupp.linearCombination_apply,Finsupp.sum,map_sum,map_smul,
    Coalgebra.poly,map_neg,Submodule.coe_sum,SetLike.val_smul]
  rfl

/-- Test a rational combination only when it occurs as the indicated
specialization difference. No map on the quotient is part of this test. -/
def FunctionalEquation : Prop :=
  ∀ j, j ≤ i → ∀ (c : Points F η →₀ ℚ) (y : A (RatFunc F)),
    y ∈ (affine (RatFunc F)).weights (j+2) →
    cutMod (R (j+1) (RatFunc F)) y = 0 →
    atPoint (0:F) y - atPoint (1:F) y = affineCombination F η j c →
    Finsupp.linearCombination ℚ (fun (x : Points F η)
      (σ : PeriodCriterion.Place F (j+2)) => normalized (j+2) (σ.val.embedding x.val)) c = 0

theorem functional_iff_relations : FunctionalEquation F i η ↔ RelationTest F i η := by
  constructor
  · intro h j hj c hc
    have hz : bar F (affineCombination F η j c) = 0 := by
      rw [project_combination,LinearMap.mem_ker.mp hc]
      rfl
    obtain ⟨y,hy,hd,he⟩ := (zero_iff_difference F (j+1) _
      (affineCombination_weight F η j c)).mp hz
    exact h j hj c y hy hd he
  · intro h j hj c y hy hd he
    apply LinearMap.mem_ker.mp
    apply h j hj
    apply LinearMap.mem_ker.mpr
    apply Subtype.ext
    rw [← project_combination]
    exact (zero_iff_difference F (j+1) _ (affineCombination_weight F η j c)).mpr ⟨y,hy,hd,he⟩

end GoncharovCut.Presentation.Spec
#print axioms GoncharovCut.Presentation.Spec.functional_iff_relations
