import GoncharovTopGraded
import GoncharovTopWords
import GoncharovArchFinal

/-!
The associated graded map is onto at maximal word length in each
weight ≥ 3 over every infinite field. Injectivity at this length
is a separate kernel assertion.
-/
noncomputable section
open scoped Classical
namespace GoncharovCut.Presentation.Spec
set_option maxHeartbeats 5600000
set_option synthInstance.maxHeartbeats 440000
set_option synthInstance.maxSize 860
set_option maxRecDepth 4100
variable (F : Type) [Field F] [Infinite F]

theorem top_surjection (i k : ℕ) (hi : 1 ≤ i) (hk : i+2 ≤ 2*(k+1)+1) :
    ∃ e : (formal F).gr (i+2) k →ₗ[ℚ] Shuffle.model (degree i) (i+2) (k+1) (formal F).K,
    Function.Surjective e ∧ ∀ x : (formal F).D (i+2) (k+1),
      Shuffle.evaluate (degree i) (i+2) (k+1) (formal F).K (Nat.succ_pos k)
        (e (Submodule.Quotient.mk x)) = (formal F).iterated (independent F) (degree i) (i+2) k x.val :=
  (formal F).gradedSurjection (independent F) (degree i) (i+2) k (top_words F i k hi hk)

theorem maximal_surjection (i : ℕ) (hi : 1 ≤ i) :
    let k := (i+2)/2 - 1
    ∃ e : (formal F).gr (i+2) k →ₗ[ℚ] Shuffle.model (degree i) (i+2) (k+1) (formal F).K,
    Function.Surjective e ∧ ∀ x : (formal F).D (i+2) (k+1),
      Shuffle.evaluate (degree i) (i+2) (k+1) (formal F).K (Nat.succ_pos k)
        (e (Submodule.Quotient.mk x)) = (formal F).iterated (independent F) (degree i) (i+2) k x.val :=
  top_surjection F i ((i+2)/2 - 1) hi (by omega)

end GoncharovCut.Presentation.Spec
#print axioms GoncharovCut.Presentation.Spec.top_surjection
#print axioms GoncharovCut.Presentation.Spec.maximal_surjection
