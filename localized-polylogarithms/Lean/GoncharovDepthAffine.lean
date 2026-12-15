import GoncharovDepthReduction
import GoncharovCutAffine

/-!
# Detecting depth on affine quotients by homogeneous binary brackets

The tests in the statement need no chosen projection. Any assignment of
homogeneous covectors may be used. For sufficiency one takes the covectors
obtained by projecting the full dual to each weight.
-/
noncomputable section
open scoped Classical
namespace GoncharovCut
set_option maxHeartbeats 5200000
set_option synthInstance.maxHeartbeats 380000
set_option synthInstance.maxSize 740
set_option maxRecDepth 3800

namespace Coalgebra
variable {F I V : Type*} [Field F] [AddCommGroup V] [Module ℚ V]
  (B : Coalgebra F V) (hi : iSupIndep B.weights) (wt : I → ℕ) (n k : ℕ)

/-- Applying all homogeneous bracket tests of length k+1 and weight n. -/
def VanishesOnBrackets (x : V) : Prop :=
  ∀ f : I → Module.Dual ℚ V → Module.Dual ℚ V, B.Graded wt f →
    ∀ t : Tree I (Module.Dual ℚ V), t.size = k+1 → t.mass wt = n → B.bracket f t x = 0

variable [Fintype I] [DecidableEq I]

theorem mem_depth_iff_tests (hc : B.conclusion hi wt n k) (x : B.weights n) :
    x ∈ B.depth (B.weights n) n k ↔
      ∀ t : Tree I (Module.Dual ℚ V), t.size = k+1 → t.mass wt = n →
        B.bracket (B.tests hi wt) t x.val = 0 := by
  rw [hc.1,LinearMap.mem_ker]
  constructor
  · exact fun he t hl hm => congrFun he ⟨t,hl,hm⟩
  · intro h
    funext t
    exact h t.val t.property.1 t.property.2

theorem mem_depth_iff_brackets (hc : B.conclusion hi wt n k) (x : B.weights n) :
    x ∈ B.depth (B.weights n) n k ↔ B.VanishesOnBrackets wt n k x.val := by
  constructor
  · intro hx f hf t ht hm
    exact congrFun (LinearMap.mem_ker.mp (B.upper wt f _ n hf k hx)) ⟨t,ht,hm⟩
  · intro hx
    exact (B.mem_depth_iff_tests hi wt n k hc x).mpr (hx _ (B.tests_graded hi wt))

end Coalgebra

namespace Presentation
variable {F : Type} [Field F] {J : Type*}

theorem affineExtra_depth_iff (S : Set (Free F))
    (h : ∀ x ∈ S, cutLinear (Aextra S) x = 0)
    (hh : ∀ x ∈ S, ∀ m, component m x = x ∨ component m x = 0)
    (i : ℕ) (b : J → Fˣ)
    (hg : Submodule.span ℚ
      (Set.range ((affineExtra S h).diagonal (degree i) (lower i) b)) = ⊤)
    (m : Fin (i+1)) (k : ℕ) (x : (affineExtra S h).weights (m.val+2)) :
    x ∈ (affineExtra S h).depth ((affineExtra S h).weights (m.val+2)) (m.val+2) k ↔
      (affineExtra S h).VanishesOnBrackets (degree i) (m.val+2) k x.val :=
  (affineExtra S h).mem_depth_iff_brackets (affineExtra_indep S h hh) (degree i) _ k
    (structural _ ((basic_le_Arel F).trans (Arel_le_extra S)) ((compatible_Aextra S).mpr h)
      (homogeneous_Aextra S hh) i b hg m k) x

theorem affine_depth_iff (i : ℕ) (b : J → Fˣ)
    (hg : Submodule.span ℚ
      (Set.range ((affine F).diagonal (degree i) (lower i) b)) = ⊤)
    (m : Fin (i+1)) (k : ℕ) (x : (affine F).weights (m.val+2)) :
    x ∈ (affine F).depth ((affine F).weights (m.val+2)) (m.val+2) k ↔
      (affine F).VanishesOnBrackets (degree i) (m.val+2) k x.val :=
  (affine F).mem_depth_iff_brackets (affine_indep F) (degree i) _ k
    (structural _ (basic_le_Arel F) (compatible_Arel F) (homogeneous_Arel F) i b hg m k) x

end Presentation
end GoncharovCut
#print axioms GoncharovCut.Coalgebra.mem_depth_iff_tests
#print axioms GoncharovCut.Coalgebra.mem_depth_iff_brackets
#print axioms GoncharovCut.Presentation.affineExtra_depth_iff
#print axioms GoncharovCut.Presentation.affine_depth_iff
