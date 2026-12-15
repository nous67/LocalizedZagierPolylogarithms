import GoncharovTopWordsLetters
import GoncharovTopProjection

/-!
# Surjectivity of the iterated cut onto words of maximal length

In each weight the consecutive-zero blocks realize every word in the
longest possible length. The argument also covers larger lengths, when
there are no weight patterns. It uses only the simultaneous generation
of weights two and three over the original infinite field.
-/
noncomputable section
open DepthLift
namespace GoncharovCut.Presentation.Spec
set_option maxHeartbeats 6200000
set_option synthInstance.maxHeartbeats 440000
set_option synthInstance.maxSize 860
set_option maxRecDepth 4100

variable (F : Type) [Field F] [Infinite F]

theorem top_words (i k : ℕ) (hi : 1 ≤ i) (hk : i+2 ≤ 2*(k+1)+1) :
    Submodule.map ((formal F).iterated (independent F) (degree i) (i+2) k)
      ((formal F).D (i+2) (k+1)) = (formal F).words (degree i) (i+2) (k+1) := by
  let B := formal F
  let wt := degree i
  let n := i+2
  let X := B.weights n
  let f := B.tests (independent F) wt
  let v := B.evaluate wt
  let u := B.diagonal wt (lower i) id
  apply le_antisymm
  · refine le_trans (Submodule.map_mono ?_)
      (B.word_upper (independent F) wt (covers i) (anti F) (jacobi F) n k)
    exact B.upper wt f X n (B.tests_graded (independent F) wt) (k+1)
  · have hcut := B.lift_cut wt f X n (B.labelled_mem n) v id u (lower i)
      (B.tests_graded (independent F) wt) (B.letter_eval (independent F) wt (lower i) id) k
    unfold Coalgebra.words
    rw [← image_lifts_partial wt n u (top_letters F i k hi hk) (GoncharovCut.word wt v n (k+1))
      (B.iterated (independent F) wt n k) (B.lift X n (B.labelled_mem n) id k) hcut]
    apply Submodule.map_mono
    apply Submodule.span_le.mpr
    rintro _ ⟨a,rfl⟩
    exact B.lift_mem X n (B.labelled_mem n) id k a

end GoncharovCut.Presentation.Spec
#print axioms GoncharovCut.Presentation.Spec.top_words
