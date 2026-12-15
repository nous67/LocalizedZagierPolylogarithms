import GoncharovCyclicCancel
import GoncharovCutNumberField
import GoncharovCoordinateTests

/-!
# From simultaneous rational generation to depth for homogeneous presentations

The first implication only needs an arbitrary field, a homogeneous
quotient compatible with the single cut, and the simultaneous generation
hypothesis. The number field implication replaces generation by a map
with checkable tensor components and prescribed values on classical
symbols. The target on each graded piece is the span of word functions
on homogeneous tests. Identification with a separately defined shuffle
quotient is a further issue.
-/
noncomputable section
open GoncharovCut Goncharov
open scoped Classical TensorProduct
namespace GoncharovCut
set_option maxHeartbeats 7200000
set_option synthInstance.maxHeartbeats 480000
set_option synthInstance.maxSize 720
set_option maxRecDepth 3900

section Field
variable {F : Type} [Field F] {V : Type*} [AddCommGroup V] [Module ℚ V] {J : Type*}

theorem Coalgebra.primitive_span (B : Coalgebra F V) (i : ℕ) (b : J → Fˣ)
    (hg : Submodule.span ℚ (Set.range (B.diagonal (degree i) (lower i) b)) = ⊤)
    (m : Fin (i+1)) :
    B.K (m.val+2) = Submodule.span ℚ (Set.range (fun x => B.poly (m.val+2) (b x))) := by
  let f : B.Letters i →ₗ[ℚ] V := (B.K (degree i m)).subtype.comp
    (LinearMap.proj (R := ℚ) (φ := fun j => ↥(B.K (degree i j))) m)
  have he : LinearMap.range f = B.K (m.val+2) := by
    apply le_antisymm
    · rintro _ ⟨x,rfl⟩
      exact (x m).property
    · intro z hz
      let y : B.K (degree i m) := ⟨z,hz⟩
      refine ⟨Pi.single m y,?_⟩
      change ((Pi.single m y : B.Letters i) m).val = z
      rw [Pi.single_eq_same]
  rw [← he,← Submodule.map_top,← hg,Submodule.map_span,← Set.range_comp]
  rfl

namespace Presentation
variable (W : Submodule ℚ (Free F)) (hb : basic F ≤ W) (hc : Compatible W) (hh : Homogeneous W)

/-- All weights 2 through i+2, all depths, over the original field. -/
theorem structural (i : ℕ) (b : J → Fˣ)
    (hg : Submodule.span ℚ
      (Set.range ((coalgebra W hb hc).diagonal (degree i) (lower i) b)) = ⊤)
    (m : Fin (i+1)) (k : ℕ) :
    (coalgebra W hb hc).conclusion (weights_indep W hb hc hh) (degree i) (m.val+2) k :=
  (coalgebra W hb hc).depth_from_generation (weights_indep W hb hc hh)
    (degree i) (covers i) (dualBracket_antisymm W hb hc) (jacobi W hb hc) (lower i) b hg m k

end Presentation
end Field

namespace Presentation
variable {F : Type} [Field F] [NumberField F] {η : ℝ}
    (W : Submodule ℚ (Free F)) (hb : basic F ≤ W) (hc : Compatible W) (hh : Homogeneous W)
    (i : ℕ) (hη : 0 < η)

include hη in
/-- The period realization is the remaining mathematical input for this
presentation. A test on rational vectors suffices for tensor membership. -/
theorem comparison_depth
    (A : (ℝ ⊗[ℚ] (coalgebra W hb hc).Letters i) →ₗ[ℝ] GoncharovTensor.Target F i)
    (hA : Function.Injective A)
    (hspace : ∀ y : (coalgebra W hb hc).Letters i,
      GoncharovTensor.LocalTests F i (A ((1:ℝ) ⊗ₜ[ℚ] y)))
    (hcol : ∀ x : Points F η, A ((1:ℝ) ⊗ₜ[ℚ] (coalgebra W hb hc).symbols i x) =
      GoncharovTensor.krsColumn F i x.val) :
    LinearMap.range A = GoncharovTensor.space F i ∧
    Submodule.span ℚ (Set.range ((coalgebra W hb hc).symbols i (η:=η))) = ⊤ ∧
    ∀ m : Fin (i+1),
      (coalgebra W hb hc).K (m.val+2) = Submodule.span ℚ
        (Set.range (fun x : Points F η => (coalgebra W hb hc).poly (m.val+2) x.val)) ∧
      ∀ k : ℕ, (coalgebra W hb hc).conclusion
        (weights_indep W hb hc hh) (degree i) (m.val+2) k := by
  have he := (coalgebra W hb hc).generation i hη A hA
    (fun y => (GoncharovTensor.local_iff F i _).mp (hspace y)) hcol
  exact ⟨he.1,he.2,fun m =>
    ⟨(coalgebra W hb hc).primitive_span i (asUnit (F:=F) (η:=η)) he.2 m,
     structural W hb hc hh i (asUnit (F:=F) (η:=η)) he.2 m⟩⟩

end Presentation
end GoncharovCut

#print axioms GoncharovCut.Coalgebra.primitive_span
#print axioms GoncharovCut.Presentation.structural
#print axioms GoncharovCut.Presentation.comparison_depth
