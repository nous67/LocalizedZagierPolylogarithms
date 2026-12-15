import GoncharovEdgeComparison
import NumberFieldStatements

/-!
# Homogeneous edges and the number-field comparison

The number-field argument uses a result identifying the image of the
arithmetic edge in degree n with the full kernel in that degree. The
isomorphism with the formal model must keep the degree-one summand.
This file recovers the weights by pullback, constructs the projections
used for line tests, and tracks the supplied edge under realization.

The realization, the edge assertions and Borel's rank remain external.
-/
noncomputable section
open scoped Classical TensorProduct
open Module NumberField PeriodCriterion
set_option maxHeartbeats 5800000
set_option synthInstance.maxHeartbeats 470000
set_option synthInstance.maxSize 900
set_option maxRecDepth 4100

namespace GoncharovCut.Presentation.Spec
open NumberField.InfinitePlace
open Cofree

variable (F : Type) [Field F] [NumberField F]

section Weight
variable {C : Type} [AddCommGroup C] [Module ℚ C]
    (ρ : C ≃ₗ[ℚ] Full.V (W F))

/-- Pull back the degree n summand with zero logarithm coordinate.
Only weights at least two will be used. -/
def pulledWeight (n : ℕ) : Submodule ℚ C :=
  (((formal F).weights n).prod (⊥ : Submodule ℚ (Full.G F))).comap ρ.toLinearMap

theorem pulledWeight_iff (n : ℕ) (x : C) :
    x ∈ pulledWeight F ρ n ↔ (ρ x).1 ∈ (formal F).weights n ∧ (ρ x).2 = 0 :=
  Iff.rfl

/-- If a grading is already given, the ordinary degree-preservation
condition identifies that summand with the pullback. -/
theorem pulledWeight_eq (n : ℕ) (U : Submodule ℚ C)
    (h : U.map ρ.toLinearMap = ((formal F).weights n).prod (⊥ : Submodule ℚ (Full.G F))) :
    pulledWeight F ρ n = U := by
  unfold pulledWeight
  rw [← h]
  exact Submodule.comap_map_eq_of_injective (show Function.Injective ρ.toLinearMap from ρ.injective) U

end Weight

variable (E : ℕ → Type) [∀ n, AddCommGroup (E n)] [∀ n, Module ℚ (E n)]

/-- The supplied arithmetic spaces E n correspond to K_{2n−1}(F) over ℚ.
Use multiplier one when both cobrackets are already in the same convention.
The comparison involves no projection, no rank, and no scalar period data. -/
structure EdgeRealization where
  C : Type
  [addC : AddCommGroup C]
  [modC : Module ℚ C]
  δ : C →ₗ[ℚ] C ⊗[ℚ] C
  ρ : C ≃ₗ[ℚ] Full.V (W F)
  multiplier : ℚ
  nonzero : multiplier ≠ 0
  cut : ∀ x, fullCut F (ρ x).1 = multiplier • TensorProduct.congr ρ ρ (δ x)
  edge : ∀ n, E n →ₗ[ℚ] C
  exactEdge : ∀ n, 2 ≤ n → EdgeExact δ (pulledWeight F ρ n) (edge n)

attribute [instance] EdgeRealization.addC EdgeRealization.modC

namespace EdgeRealization
variable (R : EdgeRealization F E)

def normalizedCut : R.C →ₗ[ℚ] R.C ⊗[ℚ] R.C := R.multiplier • R.δ

theorem normalizedCut_apply (x : R.C) :
    fullCut F (R.ρ x).1 = TensorProduct.congr R.ρ R.ρ (normalizedCut F E R x) := by
  rw [R.cut,normalizedCut,LinearMap.smul_apply,map_smul]

theorem normalizedEdge (n : ℕ) (hn : 2 ≤ n) :
    EdgeExact (normalizedCut F E R) (pulledWeight F R.ρ n) (R.edge n) :=
  EdgeExact.scale _ _ _ (R.exactEdge n hn) _ R.nonzero

def projection (n : ℕ) : pulledWeight F R.ρ n →ₗ[ℚ] E n :=
  if h : 2 ≤ n then EdgeExact.projection _ _ _ (normalizedEdge F E R n h) else 0

theorem line_test (n : ℕ) (hn : 2 ≤ n) :
    Cofree.LineLifts ((normalizedCut F E R).comp (pulledWeight F R.ρ n).subtype)
      (projection F E R n) := by
  rw [projection,dif_pos hn]
  exact EdgeExact.line_lifts _ _ _ (normalizedEdge F E R n hn)

/-- There is no basis choice in the inverse of this identification. -/
def equivalence (j : ℕ) : ↥(LinearMap.ker (primitiveCut F j)) ≃ₗ[ℚ] E (j+2) :=
  cofreePrimitiveEquiv F j (normalizedCut F E R) R.ρ (normalizedCut_apply F E R)
    (pulledWeight F R.ρ (j+2)) (pulledWeight_iff F R.ρ (j+2))
    (projection F E R (j+2)) (line_test F E R _ (by omega))

/-- This is the original arithmetic edge followed by the realization. -/
theorem inverse_realizes_edge (j : ℕ) (x : E (j+2)) :
    (((equivalence F E R j).symm x).val.val,(0 : Full.G F)) = R.ρ (R.edge (j+2) x) := by
  have h := normalizedEdge F E R (j+2) (by omega)
  let e := realizationPrimitiveEquiv F j (normalizedCut F E R) R.ρ
    (normalizedCut_apply F E R) (pulledWeight F R.ρ (j+2)) (pulledWeight_iff F R.ρ (j+2))
  let y := (equivalence F E R j).symm x
  have hp : projection F E R (j+2) (e y).val = x :=
    (equivalence F E R j).apply_symm_apply x
  rw [projection,dif_pos (show 2 ≤ j+2 by omega)] at hp
  have he : R.edge (j+2) x = (e y).val.val := by
    rw [← hp]
    exact EdgeExact.edge_retraction _ _ _ h _ (EdgeExact.projection_edge _ _ _ h)
      (e y).val (LinearMap.mem_ker.mp (e y).property)
  rw [he]
  exact (R.ρ.apply_symm_apply (y.val.val,0)).symm

/-- The inverse is uniquely determined by the edge even if the projections
chosen on nonprimitive elements change. -/
theorem equivalence_unique (j : ℕ)
    (f : ↥(LinearMap.ker (primitiveCut F j)) ≃ₗ[ℚ] E (j+2))
    (hf : ∀ x, ((f.symm x).val.val,(0 : Full.G F)) = R.ρ (R.edge (j+2) x)) :
    f = equivalence F E R j := by
  have h : f.symm = (equivalence F E R j).symm := by
    apply LinearEquiv.ext
    intro x
    exact Subtype.ext (Subtype.ext (congrArg Prod.fst
      ((hf x).trans (inverse_realizes_edge F E R j x).symm)))
  exact congrArg LinearEquiv.symm h

variable (hf : ∀ n, 2 ≤ n → Module.Finite ℚ (E n))
    (hb : ∀ n, 2 ≤ n → finrank ℚ (E n) ≤
      if Even n then nrComplexPlaces F else nrRealPlaces F + nrComplexPlaces F)

/-- Assemble the hypotheses for every finite weight bound simultaneously. -/
def graded (i : ℕ) : GradedComparison F i where
  C := R.C
  δ := normalizedCut F E R
  realization := R.ρ
  cut := normalizedCut_apply F E R
  U := pulledWeight F R.ρ
  grade n _ _ := pulledWeight_iff F R.ρ n
  E := E
  π := projection F E R
  lines n hn _ := line_test F E R n hn
  finite n hn _ := hf n hn
  rank n hn _ := hb n hn

include R hf hb in
theorem rank_bound (i : ℕ) : PrimitiveBound F i :=
  rank_from_citations F i (graded F E R hf hb i)

end EdgeRealization
end GoncharovCut.Presentation.Spec
open GoncharovCut.Presentation.Spec
#print axioms pulledWeight_iff
#print axioms pulledWeight_eq
#print axioms EdgeRealization.normalizedCut_apply
#print axioms EdgeRealization.normalizedEdge
#print axioms EdgeRealization.line_test
#print axioms EdgeRealization.inverse_realizes_edge
#print axioms EdgeRealization.equivalence_unique
#print axioms EdgeRealization.graded
#print axioms EdgeRealization.rank_bound
