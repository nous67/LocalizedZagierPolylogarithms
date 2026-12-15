import PairConditionLaw
import JointSamples

/-!
# Regrouping one free block into paired draws

A bijection assigns each elementary occurrence to exactly one side of
one free pair. The product of all occurrences and the atomic weight are
preserved. Taking products within the pairs may have collisions, whose
masses are added in the last step.
-/
noncomputable section
open Finset NumberField PairedOne
open scoped Classical
namespace PairCondition
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 200000

variable {F : Type} [Field F] {ι C : Type*} {k : ℕ}
    (q : Frame ι C) (s : ι ⊕ ι ≃ Option (Fin k)) (S : C → Finset (𝓞 F)) (w : C → 𝓞 F → ℝ)
    (x : Labels C k)

def pairVector (v : JointSamples.Sample S x) : ι → 𝓞 F :=
  fun i => (v (s (.inl i))).val * (v (s (.inr i))).val

theorem pairValue [Fintype ι] (v : JointSamples.Sample S x) :
    JointSamples.value S x v = ∏ i, pairVector s S x v i := by
  unfold JointSamples.value
  rw [← s.prod_comp, Fintype.prod_sum_type,← prod_mul_distrib]
  rfl

namespace Frame


def Matches : Prop :=
  (∀ i, q.left i = BlockIntegral.label x.head x.tail (s (.inl i))) ∧
  (∀ i, q.right i = BlockIntegral.label x.head x.tail (s (.inr i)))

variable (h : q.Matches s x)

def regroup (h : q.Matches s x) (v : JointSamples.Sample S x) : q.Sample S :=
  fun i =>
    (⟨(v (s (.inl i))).val, by rw [h.1 i]; exact (v (s (.inl i))).property⟩,
     ⟨(v (s (.inr i))).val, by rw [h.2 i]; exact (v (s (.inr i))).property⟩)

theorem regroup_products (v : JointSamples.Sample S x) :
    q.products S (q.regroup s S x h v) = pairVector s S x v := rfl

theorem regroup_injective : Function.Injective (q.regroup s S x h) := by
  intro v u he
  funext j
  obtain ⟨i,rfl⟩ := s.surjective j
  apply Subtype.ext
  cases i with
  | inl i => exact congrArg (fun t => (t i).1.val) he
  | inr i => exact congrArg (fun t => (t i).2.val) he

variable [Fintype ι]

theorem regroup_bijective : Function.Bijective (q.regroup s S x h) := by
  refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨q.regroup_injective s S x h,?_⟩
  unfold JointSamples.Sample Sample Draw
  rw [Fintype.card_pi,Fintype.card_pi,← s.prod_comp,Fintype.prod_sum_type,← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  rw [Fintype.card_prod,h.1 i,h.2 i]

theorem regroup_weight (v : JointSamples.Sample S x) :
    JointSamples.weight S w x v = q.weight S w (q.regroup s S x h v) := by
  unfold JointSamples.weight weight
  rw [← s.prod_comp,Fintype.prod_sum_type,← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  change _ = w (q.left i) (v (s (.inl i))).val * w (q.right i) (v (s (.inr i))).val
  rw [h.1 i,h.2 i]

include h in
theorem push_samples (Ψ : (ι → 𝓞 F) → ℝ) :
    (∑ v : JointSamples.Sample S x, JointSamples.weight S w x v * Ψ (pairVector s S x v)) =
      ∑ y ∈ q.support S, (∏ i, q.marginal S w i (y i)) * Ψ y := by
  rw [q.push S w Ψ]
  refine Fintype.sum_bijective _ (q.regroup_bijective s S x h) _ _ fun v => ?_
  rw [q.regroup_weight s S w x h, q.regroup_products s S x h]

end Frame
end PairCondition

#print axioms PairCondition.pairValue
#print axioms PairCondition.Frame.regroup_products
#print axioms PairCondition.Frame.regroup_injective
#print axioms PairCondition.Frame.regroup_bijective
#print axioms PairCondition.Frame.regroup_weight
#print axioms PairCondition.Frame.push_samples
