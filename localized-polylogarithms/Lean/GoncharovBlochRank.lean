import GoncharovBlochFree
import GoncharovBlochBoundary
import GoncharovBlochLinear
import GoncharovHigherEquations

/-!
# From the classical five-term group to the formal quotient

The Bloch group below is the rational kernel for x ∧ (1−x).
The comparison is always onto on this kernel. The classical upper
rank bound alone suffices for the isomorphism on the whole pre-Bloch
group. This route uses the already constructed Bloch–Wigner period.
-/
noncomputable section
open scoped Classical TensorProduct
open Module NumberField PeriodCriterion GoncharovPeriod ZagierIntegral
open GoncharovCut GoncharovCut.Presentation GoncharovCut.Presentation.Spec
namespace GoncharovBloch
set_option maxHeartbeats 4600000
set_option synthInstance.maxHeartbeats 410000
set_option synthInstance.maxSize 860
set_option maxRecDepth 4100

variable (F : Type) [Field F] [NumberField F]

def boundary : Pre F →ₗ[ℚ] ⋀[ℚ]^2 (Full.G F) := (d F).comp (proj F)

theorem boundary_symbol (x : F) :
    boundary F (symbol F x) = exteriorPower.ιMulti ℚ 2 ![Full.log x,Full.log (1-x)] :=
  d_val F _ x (proj_symbol F x)

abbrev Bloch := LinearMap.ker (boundary F)

def period : Pre F →ₗ[ℚ] Reg F 0 := (GoncharovBW.coordinates F 0).comp (proj F)

theorem period_symbol (x : F) (v : Place F 2) :
    period F (symbol F x) v = globalPeriod 2 (v.val.embedding x) := by
  change GoncharovBW.realizeD v.val.embedding (proj F (symbol F x)).val = _
  rw [proj_symbol,GoncharovBW.classicalD]

theorem in_bloch_iff (y : Pre F) :
    y ∈ Bloch F ↔ proj F y ∈ LinearMap.ker (primitiveCut F 0) := by
  rw [← ker_d]
  rfl

def onPrimitives : Bloch F →ₗ[ℚ] LinearMap.ker (primitiveCut F 0) :=
  ((proj F).domRestrict (Bloch F)).codRestrict _ fun y => (in_bloch_iff F y.val).mp y.property

theorem primitives_onto : Function.Surjective (onPrimitives F) := by
  rintro ⟨y,hy⟩
  obtain ⟨z,rfl⟩ := proj_onto F y
  exact ⟨⟨z,(in_bloch_iff F z).mpr hy⟩,rfl⟩

def Upper : Prop :=
  Module.Finite ℚ (Bloch F) ∧ Module.finrank ℚ (Bloch F) ≤ Fintype.card (Place F 2)

theorem upper_formal (hb : Upper F) : PrimitiveBound F 0 := by
  intro j hj
  obtain rfl : j = 0 := by omega
  have h := transfer (proj F) (d F) (Fintype.card (Place F 2)) (proj_onto F) hb
  rw [ker_d] at h
  exact h

theorem pre_bijective (hb : Upper F) : Function.Bijective (proj F) := by
  have he := (exact_dimension F 0 1 one_pos (GoncharovBW.functional F 1)
    (upper_formal F hb) 0 le_rfl).2
  refine ⟨faithful (proj F) (d F) _ (proj_onto F) hb ?_, proj_onto F⟩
  rwa [ker_d]

def primitiveEquiv (hb : Upper F) :
    ↥(Bloch F) ≃ₗ[ℚ] ↥(LinearMap.ker (primitiveCut F 0)) :=
  LinearEquiv.ofBijective (onPrimitives F)
    ⟨fun _ _ he => Subtype.ext ((pre_bijective F hb).1 (congrArg Subtype.val he)),
      primitives_onto F⟩

theorem upper_iff :
    Upper F ↔ Function.Injective (proj F) ∧ PrimitiveBound F 0 := by
  refine ⟨fun h => ⟨(pre_bijective F h).1,upper_formal F h⟩,?_⟩
  rintro ⟨hi,hb⟩
  let e := LinearEquiv.ofBijective (onPrimitives F)
    (show Function.Bijective (onPrimitives F) from
      ⟨fun _ _ he => Subtype.ext (hi (congrArg Subtype.val he)), primitives_onto F⟩)
  letI := (hb 0 le_rfl).1
  exact ⟨Module.Finite.of_surjective _ e.symm.surjective,e.finrank_eq.le.trans (hb 0 le_rfl).2⟩

theorem rank_exact (hb : Upper F) :
    Module.finrank ℚ (Bloch F) = Fintype.card (Place F 2) :=
  (primitiveEquiv F hb).finrank_eq.trans (exact_dimension F 0 1 one_pos
    (GoncharovBW.functional F 1) (upper_formal F hb) 0 le_rfl).2

theorem localized_three_det (hb : Upper F) (η : ℝ) (hη : 0 < η) :
    ∃ w : Place F 3 → FormalZ F, (∀ j, sumBoundary F (globalValues F) 1 (w j) = 0) ∧
      (∀ j, Supported F η (w j)) ∧
      (basis F 1).det (fun j => classicalColumn F 1 (w j)) ≠ 0 := by
  apply low_det F 1 η hη (by decide)
  intro j hj
  obtain rfl : j = 0 := by omega
  exact upper_formal F hb

end GoncharovBloch
open GoncharovBloch
#print axioms boundary_symbol
#print axioms period_symbol
#print axioms primitives_onto
#print axioms upper_formal
#print axioms pre_bijective
#print axioms primitiveEquiv
#print axioms upper_iff
#print axioms rank_exact
#print axioms localized_three_det
