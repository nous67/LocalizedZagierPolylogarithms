import GoncharovDepthReduction

/-!
# Spanning depth by the explicit consecutive-zero blocks
For a weight n, the blocks of lengths 1 through min(k, n/2)
already span depth k. At k = n/2 they span the entire weight.
-/
noncomputable section
open DepthLift
namespace GoncharovCut
set_option maxHeartbeats 6200000
set_option synthInstance.maxHeartbeats 390000
set_option maxRecDepth 3300

variable {F V J : Type*} [Field F] [AddCommGroup V] [Module ℚ V]
namespace Coalgebra
variable (B : Coalgebra F V) (b : J → Fˣ) (n : ℕ)

def blocks (k : ℕ) : Submodule ℚ (B.weights n) :=
  Submodule.span ℚ {x | ∃ j : ℕ, j < k ∧
    ∃ a, B.lift (B.weights n) n (B.labelled_mem n) b j a = x}

theorem monotone_blocks : Monotone (B.blocks b n) := by
  intro s t h
  apply Submodule.span_mono
  rintro x ⟨j,hj,a,rfl⟩
  exact ⟨j,lt_of_lt_of_le hj h,a,rfl⟩

theorem blocks_le (k : ℕ) : B.blocks b n k ≤ B.depth (B.weights n) n k := by
  apply Submodule.span_le.mpr
  rintro x ⟨j,hj,a,rfl⟩
  exact B.monotone_depth (B.weights n) n hj
    (B.lift_mem (B.weights n) n (B.labelled_mem n) b j a)

variable (hi : iSupIndep B.weights) (i : ℕ)

theorem half_kernel (k : ℕ) (hk : n / 2 ≤ k) :
    LinearMap.ker (B.iterated hi (degree i) n k) = ⊤ := by
  apply top_unique
  intro x _
  apply LinearMap.mem_ker.mpr
  funext t
  have h := t.val.bound (degree i) (lower i)
  rw [t.property.1,t.property.2] at h
  omega

variable (hs : B.Anti) (hj : B.Jacobi)
    (hg : Submodule.span ℚ (Set.range (B.diagonal (degree i) (lower i) b)) = ⊤)

include hs hj hg in
theorem blocks_kernel (m : Fin (i+1)) (k : ℕ) :
    B.blocks b (m.val+2) k = LinearMap.ker (B.iterated hi (degree i) (m.val+2) k) := by
  let w := degree i
  let d := m.val+2
  let X := B.weights d
  let f := B.tests hi w
  have h := B.lift_cut w f X d (B.labelled_mem d) (B.evaluate w) b
    (B.diagonal w (lower i) b) (lower i) (B.tests_graded hi w) (B.letter_eval hi w (lower i) b)
  refine filtered_descent (B.blocks b d) (B.monotone_blocks b d)
    (B.iterated hi w d) (B.initial_zero hi w m)
    (fun j => (B.blocks_le b d j).trans (B.upper w f X d (B.tests_graded hi w) j)) ?_ k
  intro j
  refine (B.word_upper hi w (covers i) hs hj d j).trans ?_
  unfold words
  rw [← image_lifts w d (B.diagonal w (lower i) b) hg (word w (B.evaluate w) d (j+1))
    (B.iterated hi w d j) (B.lift X d (B.labelled_mem d) b j) (h j)]
  apply Submodule.map_mono
  apply Submodule.span_le.mpr
  rintro x ⟨a,rfl⟩
  exact Submodule.subset_span ⟨j,Nat.lt_succ_self _,a,rfl⟩

include hi hs hj hg in
theorem blocks_depth (m : Fin (i+1)) (k : ℕ) :
    B.blocks b (m.val+2) (min k ((m.val+2)/2)) = B.depth (B.weights (m.val+2)) (m.val+2) k := by
  have he := (B.depth_from_generation hi (degree i) (covers i) hs hj (lower i) b hg m k).1
  change B.depth (B.weights (m.val+2)) (m.val+2) k =
    LinearMap.ker (B.iterated hi (degree i) (m.val+2) k) at he
  rw [B.blocks_kernel b hi i hs hj hg,he]
  rcases le_total k ((m.val+2)/2) with h|h
  · rw [min_eq_left h]
  · rw [min_eq_right h,B.half_kernel _ hi i _ le_rfl,B.half_kernel _ hi i _ h]

include hi hs hj hg in
theorem blocks_top (m : Fin (i+1)) :
    B.blocks b (m.val+2) ((m.val+2)/2) = ⊤ := by
  rw [B.blocks_kernel b hi i hs hj hg,B.half_kernel _ hi i _ le_rfl]

end Coalgebra

namespace Presentation
open Goncharov
open scoped TensorProduct Classical
variable {E : Type} [Field E] [NumberField E] {η : ℝ}
    (W : Submodule ℚ (Free E)) (hb : basic E ≤ W) (hc : Compatible W) (hh : Homogeneous W)
    (i : ℕ) (hη : 0 < η)

include hη hh in
theorem comparison_blocks
    (A : (ℝ ⊗[ℚ] (coalgebra W hb hc).Letters i) →ₗ[ℝ] GoncharovTensor.Target E i)
    (hA : Function.Injective A)
    (hspace : ∀ y : (coalgebra W hb hc).Letters i,
      GoncharovTensor.LocalTests E i (A ((1:ℝ) ⊗ₜ[ℚ] y)))
    (hcol : ∀ x : Points E η, A ((1:ℝ) ⊗ₜ[ℚ] (coalgebra W hb hc).symbols i x) =
      GoncharovTensor.krsColumn E i x.val)
    (m : Fin (i+1)) :
    let B := coalgebra W hb hc
    let n := m.val+2
    let b := asUnit (F:=E) (η:=η)
    B.blocks b n (n/2) = ⊤ ∧ ∀ k, B.blocks b n (min k (n/2)) = B.depth (B.weights n) n k := by
  let B := coalgebra W hb hc
  let b := asUnit (F:=E) (η:=η)
  have hg := (comparison_depth W hb hc hh i hη A hA hspace hcol).2.1
  have hi := weights_indep W hb hc hh
  have hs := dualBracket_antisymm W hb hc
  have hj := jacobi W hb hc
  exact ⟨B.blocks_top b hi i hs hj hg m,B.blocks_depth b hi i hs hj hg m⟩

end Presentation
end GoncharovCut
#print axioms GoncharovCut.Coalgebra.blocks_top
#print axioms GoncharovCut.Presentation.comparison_blocks
#print axioms GoncharovCut.Coalgebra.half_kernel
#print axioms GoncharovCut.Coalgebra.blocks_kernel
#print axioms GoncharovCut.Coalgebra.blocks_depth
