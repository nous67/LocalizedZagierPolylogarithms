import SupportInductionCore
import SupportTensorReduce

/-!
# Vanishing by induction on the number of active labels

Each new family has finite external degree by SupportInduction.external.
The order in the mixed difference hypothesis may vary with the family,
support and column. Interpolation at each stage preserves the full cube.
-/

noncomputable section
open Finset Metric Filter SupportTensor SupportDifference
open scoped Topology Classical
namespace SupportInduction
set_option maxHeartbeats 1600000

variable {I D J : Type} [Fintype I] [Fintype D] [Fintype J] [DecidableEq I]

theorem reduces {r : ℝ} (hr : 0 < r) : Reduces I D r := by
  intro T m hcard f hf M hM
  by_cases hD : Nonempty D
  · obtain ⟨g,hg,he⟩ := hf.reduce hr hM
    apply Column.of_sum T (fun i => T.erase i) g _ hg he
    intro i hi
    rw [card_erase_of_mem hi,hcard]
    exact le_rfl
  · haveI : IsEmpty D := not_nonempty_iff.mp hD
    exact Column.piece (T:=∅) (Piece.coefficient hf.continuousOn
      (fun x y _ => congrArg f (Subsingleton.elim x y))) (by simp)

theorem zero (w : Space I D → J → ℝ) (ok : Space I D → Prop) (r : ℝ) (n : ℕ)
    (hr : 0 < r) (hbase : Base w ok r) (helim : Elim w ok r n)
    (g : J → Space I D → ℝ) (rep : Rep r n g)
    (he : ∀ x ∈ ball 0 r, ok x → ∑ j, w x j * g j x = 0) :
    ∀ x ∈ ball 0 r, ∀ j, g j x = 0 :=
  zero_of_reduce w ok r n g (reduces hr) hbase helim rep he

end SupportInduction
#print axioms SupportInduction.reduces
#print axioms SupportInduction.zero
