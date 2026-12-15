import GoncharovFromCitations

/-!
# The two all-weight statements with separate hypotheses

The regulator statement has no formal realization or Hodge inputs.
The depth statement has no special-value or cycle comparison inputs.
The arguments in the latter are on the formal specialization quotient.
-/
noncomputable section
open scoped Classical TensorProduct
open Module NumberField PeriodCriterion ZagierIntegral ZagierReference
namespace BBDR
set_option maxHeartbeats 6400000
set_option synthInstance.maxHeartbeats 490000
set_option synthInstance.maxSize 950
set_option maxRecDepth 4400

variable (F : Type) [Field F] [NumberField F]
    (K : ℕ → Type) [∀ n, AddCommGroup (K n)] [∀ n, Module ℚ (K n)]
    (r : ∀ j, K (j+2) →ₗ[ℚ] Reg F j)
    (g : ∀ j, Quot F j →+ K (j+2))

theorem zagier_all_weights
    (hb : ∀ j, BorelLaw F j (r j))
    (hg : ∀ j, RegulatorFormula F j (r j) (g j)) :
    ∀ i : ℕ, ∀ η : ℝ, 0 < η → LocalizedRank F i (g i) η := by
  intro i η hη
  refine zagier_from_citations F i (r i) (hb i) (g i) (hg i) ?_ hη
  intro j _
  exact ⟨K (j+2),inferInstance,inferInstance,r j,hb j,
    contains_of_formula F j (r j) (g j) (hg j)⟩

end BBDR
#print axioms BBDR.zagier_all_weights

namespace GoncharovCut.Presentation.Spec
variable (F : Type) [Field F] [NumberField F] (η : ℝ)
  (a : ℕ → ℝ) (P : ComplexPeriods)

theorem goncharov_all_weights (hη : 0 < η)
    (G : ∀ i, GradedComparison F i) (hP : ∀ i, ComplexClosedFormula i a P) :
    (∀ i : ℕ, Submodule.span ℚ (Set.range ((formal F).symbols i (η:=η))) = ⊤) ∧
    ∀ n : ℕ, 2 ≤ n → ∀ k : ℕ, ∀ hk : 1 ≤ k,
      (formal F).D n k =
        LinearMap.ker ((formal F).lieCut (degree (n-2)) n k (independent F) (anti F) (jacobi F)) ∧
      ∃ e : (formal F).gr n (k-1) ≃ₗ[ℚ] Shuffle.model (degree (n-2)) n k (formal F).K,
        ∀ x : (formal F).D n k,
        ∀ t : Tree (Fin (n-2+1)) (Module.Dual ℚ (Space (W F))),
        ∀ ht : t.size = k, ∀ hm : t.mass (degree (n-2)) = n,
          Shuffle.evaluate (degree (n-2)) n k (formal F).K hk
            (e (Submodule.Quotient.mk (⟨x.val,by rw [Nat.sub_add_cancel hk]; exact x.property⟩ :
              (formal F).D n (k-1+1)))) ⟨t,ht,hm⟩ =
            (formal F).bracket ((formal F).tests (independent F) (degree (n-2))) t x.val.val := by
  exact universal_depth F η hη (fun i => relations_from_citations F i a P (hP i) η)
    (fun i => rank_from_citations F i (G i))

end GoncharovCut.Presentation.Spec
#print axioms GoncharovCut.Presentation.Spec.goncharov_all_weights
