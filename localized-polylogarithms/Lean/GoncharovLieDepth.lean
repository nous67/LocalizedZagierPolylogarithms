import GoncharovLieCut
import GoncharovBlocks
import GoncharovDepthAffine

/-!
# From simultaneous generation to the depth theorem in Lie words

The first layer is identified with the kernel of the single truncated
cut. The higher graded pieces are actual quotients by shuffle relations,
with the isomorphism specified by evaluation of the iterated cut.
-/
noncomputable section
open scoped Classical
namespace GoncharovCut
set_option maxHeartbeats 5500000
set_option synthInstance.maxHeartbeats 420000
set_option synthInstance.maxSize 780
set_option maxRecDepth 3200

variable {F : Type} [Field F] {J : Type*}

namespace Coalgebra
variable {V : Type*} [AddCommGroup V] [Module ℚ V]
    (B : Coalgebra F V) (n : ℕ)

def firstLayer (m : ℕ) : Submodule ℚ V := Submodule.map (B.weights m).subtype (B.D m 1)

theorem first_le : B.firstLayer n ≤ B.K n := by
  rw [firstLayer,D,depth,Submodule.map_span]
  apply Submodule.span_le.mpr
  rintro _ ⟨x,⟨e,L,_,hn,hx⟩,rfl⟩
  refine ⟨x.property,LinearMap.mem_ker.mpr ?_⟩
  change B.d x.val = 0
  rw [← hx]
  exact B.small_primitive e L hn

theorem letter_first (x : Fˣ) (hn : 2 ≤ n) : B.poly n x ∈ B.firstLayer n := by
  let z := B.poly n x
  have hz : z ∈ B.weights n := (B.poly_mem n hn x).1
  refine ⟨⟨z,hz⟩,?_,rfl⟩
  apply (Submodule.neg_mem_iff _).mp
  apply Submodule.subset_span
  refine ⟨path (fun _ => x),block 0 1 n,block_length _ _ _ (by omega),by rw [nz_block],?_⟩
  change B.cor _ = -B.poly n x
  rw [← B.normalize (fun _ => x) 0 n hn,neg_neg]

variable (i : ℕ) (b : J → Fˣ)
    (hg : Submodule.span ℚ (Set.range (B.diagonal (degree i) (lower i) b)) = ⊤)

include hg in
theorem first_eq (m : Fin (i+1)) : B.firstLayer (m.val+2) = B.K (m.val+2) := by
  refine le_antisymm (B.first_le _) ?_
  rw [B.primitive_span i b hg m]
  apply Submodule.span_le.mpr
  rintro _ ⟨x,rfl⟩
  exact B.letter_first _ (b x) (by omega)

variable (hi : iSupIndep B.weights) (hs : B.Anti) (hj : B.Jacobi)

/-- The substantive depth claims for all weights through i+2. -/
def depthResult : Prop :=
  ∀ m : Fin (i+1),
    let d := m.val+2
    B.firstLayer d = B.K d ∧
    B.blocks b d (d/2) = ⊤ ∧
    ∀ k : ℕ,
      B.blocks b d (min k (d/2)) = B.D d k ∧
      B.lieConclusion (degree i) d k hi hs hj ∧
      ∀ x : B.weights d, x ∈ B.D d k ↔ B.VanishesOnBrackets (degree i) d k x.val

include hg in
theorem depthResult_of_generation : B.depthResult i b hi hs hj := by
  intro m
  refine ⟨B.first_eq i b hg m,B.blocks_top b hi i hs hj hg m,fun k => ?_⟩
  have hc := B.depth_from_generation hi (degree i) (covers i) hs hj (lower i) b hg m k
  exact ⟨B.blocks_depth b hi i hs hj hg m k,
    B.lieConclusion_of_tests (degree i) (m.val+2) k hi hs hj hc,
    B.mem_depth_iff_brackets hi (degree i) (m.val+2) k hc⟩

end Coalgebra

namespace Presentation
variable (W : Submodule ℚ (Free F)) (hb : basic F ≤ W) (hc : Compatible W) (hh : Homogeneous W)
    (i : ℕ) (b : J → Fˣ)

def depthTheorem : Prop :=
  (coalgebra W hb hc).depthResult i b (weights_indep W hb hc hh)
    (dualBracket_antisymm W hb hc) (jacobi W hb hc)

theorem depth_of_generation
    (hg : Submodule.span ℚ
      (Set.range ((coalgebra W hb hc).diagonal (degree i) (lower i) b)) = ⊤) :
    depthTheorem W hb hc hh i b :=
  (coalgebra W hb hc).depthResult_of_generation i b hg (weights_indep W hb hc hh)
    (dualBracket_antisymm W hb hc) (jacobi W hb hc)

end Presentation
end GoncharovCut
#print axioms GoncharovCut.Coalgebra.first_eq
#print axioms GoncharovCut.Coalgebra.depthResult_of_generation
#print axioms GoncharovCut.Presentation.depth_of_generation
