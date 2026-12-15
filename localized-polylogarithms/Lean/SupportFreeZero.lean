import SupportFreeStable
import SupportEliminateLocal
import SupportInduction

/-!
# Unconditional independence of sums on the contracted free log cube

Only the actual midpoint equation and the previously defined number-field
period tests occur. The proof includes the empty support, arbitrary frozen
points on the boundary, and arbitrary overlapping active supports.
-/
noncomputable section
open NumberField Metric PeriodCriterion DirectBox FiniteANOVA ZagierComparison
open SupportInduction SupportElimination
open scoped Classical
namespace SupportFree
set_option maxHeartbeats 4700000
set_option synthInstance.maxHeartbeats 330000
set_option synthInstance.maxSize 540
set_option maxRecDepth 4200

variable (F : Type) [Field F] [NumberField F] (i : ℕ) {k : ℕ}
    (e : Fin k ↪ Labels i) {η : ℝ} (hη : 0 < η)

theorem zero (he : (fixedSet e).card ≤ i+2)
    (u : Labels i → Coord F) (hu : ∀ l ∈ fixedSet e, u l ∈ cube F)
    (r : ℝ) (hr : 1/2 < r) (hr' : r < 1)
    (g : Index F i → X F k → ℝ) (rep : Rep r (i+2-(fixedSet e).card) g)
    (h : ∀ x ∈ ball 0 r, ok F i e u x → ∑ j, w F i e u hη x j * g j x = 0) :
    ∀ x ∈ ball 0 r, ∀ j, g j x = 0 := by
  let n := i+2-(fixedSet e).card
  have hf (T : Finset (Fin k)) (ht : T.card ≤ n) :
      PolynomialFiber T (w F i e u hη) (ok F i e u) :=
    fiber F i e u hη hu T (by unfold n at ht; omega)
  have hb := SupportElimination.base _ _ hr hr'.le (hf ∅ (by simp))
  have hs := SupportElimination.step _ _ (stable F i e u hη) hr hr'.le n
    (fun T ht => SlicePools.frozen (G i) e T he ht) hf
  exact SupportInduction.zero _ _ r n (by linarith) hb hs g rep h

end SupportFree
#print axioms SupportFree.zero
