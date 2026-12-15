import GoncharovCutDepth
import GoncharovCutPresentationGrading
import GoncharovTensorCorrectionKRS
import GoncharovTensorMembership

/-!
# Depth over number fields from an actual coordinate realization

The weight list is exactly 2,...,N. The points, the primitive spaces,
the columns, the cut maps, the consecutive-zero lifts, the depth
filtration and the word image are all fixed. The realization and the
Lie coalgebra data still have to be supplied in an application.
-/
noncomputable section
open NumberField Goncharov
open scoped Classical TensorProduct
namespace GoncharovCut
set_option maxHeartbeats 6200000
set_option synthInstance.maxHeartbeats 460000
set_option synthInstance.maxSize 730
set_option maxRecDepth 3500

def degree (i : ℕ) (m : Fin (i+1)) : ℕ := m.val + 2

theorem covers (i : ℕ) (m : Fin (i+1)) (r : ℕ) (hr : 2 ≤ r) (hb : r ≤ degree i m) :
    ∃ p, degree i p = r := by
  unfold degree at hb
  exact ⟨⟨r-2,by omega⟩,Nat.sub_add_cancel hr⟩

theorem lower (i : ℕ) (m : Fin (i+1)) : 2 ≤ degree i m := Nat.le_add_left 2 _

variable {F : Type} [Field F] [NumberField F] {V : Type*} [AddCommGroup V] [Module ℚ V]
    {η : ℝ}

def asUnit (x : Points F η) : Fˣ := Units.mk0 x.val (ZagierSpan.excludes F x.property).1

namespace Coalgebra
variable (B : Coalgebra F V) (i : ℕ)

abbrev Letters := ∀ m : Fin (i+1), ↥(B.K (degree i m))

def symbols (x : Points F η) : B.Letters i :=
  B.diagonal (degree i) (lower i) asUnit x

theorem symbols_apply (x : Points F η) (m : Fin (i+1)) :
    (B.symbols i x m).val = -B.cor (1 :: (List.replicate (m.val+1) 0 ++ [x.val])) := rfl

variable (hη : 0 < η)
  (A : (ℝ ⊗[ℚ] B.Letters i) →ₗ[ℝ] GoncharovTensor.Target F i)
  (hA : Function.Injective A)
  (hspace : ∀ y : B.Letters i,
    GoncharovTensor.Components F i (A ((1:ℝ) ⊗ₜ[ℚ] y)))
  (hcol : ∀ x : Points F η, A ((1:ℝ) ⊗ₜ[ℚ] B.symbols i x) = GoncharovTensor.krsColumn F i x.val)

include hη hA hspace hcol
theorem generation :
    LinearMap.range A = GoncharovTensor.space F i ∧
      Submodule.span ℚ (Set.range (B.symbols i (η:=η))) = ⊤ :=
  GoncharovTensor.krs_rational F i hη (B.symbols i) A hA
    ((GoncharovTensor.range_le_space_tmul_iff F i A).mpr hspace) hcol

theorem number_field_depth (hi : iSupIndep B.weights) (hs : B.Anti) (hj : B.Jacobi)
    (m : Fin (i+1)) (k : ℕ) :
    B.conclusion hi (degree i) (m.val+2) k :=
  B.depth_from_generation hi (degree i) (covers i) hs hj (lower i) (asUnit (η:=η))
    (B.generation i hη A hA hspace hcol).2 m k

end Coalgebra

namespace Presentation
variable (W : Submodule ℚ (Free F)) (hb : basic F ≤ W) (hc : Compatible W) (hh : Homogeneous W)
    (i : ℕ) (hη : 0 < η)

include hη in
theorem quotient_depth (hj : (coalgebra W hb hc).Jacobi)
    (A : (ℝ ⊗[ℚ] (coalgebra W hb hc).Letters i) →ₗ[ℝ] GoncharovTensor.Target F i)
    (hA : Function.Injective A)
    (hspace : ∀ y : (coalgebra W hb hc).Letters i,
      GoncharovTensor.Components F i (A ((1:ℝ) ⊗ₜ[ℚ] y)))
    (hcol : ∀ x : Points F η, A ((1:ℝ) ⊗ₜ[ℚ] (coalgebra W hb hc).symbols i x) =
      GoncharovTensor.krsColumn F i x.val)
    (m : Fin (i+1)) (k : ℕ) :
    (coalgebra W hb hc).conclusion (weights_indep W hb hc hh) (degree i) (m.val+2) k :=
  (coalgebra W hb hc).number_field_depth i hη A hA hspace hcol
    (weights_indep W hb hc hh) (dualBracket_antisymm W hb hc) hj m k

end Presentation
end GoncharovCut
#print axioms GoncharovCut.Coalgebra.generation
#print axioms GoncharovCut.Coalgebra.number_field_depth
#print axioms GoncharovCut.Presentation.quotient_depth
