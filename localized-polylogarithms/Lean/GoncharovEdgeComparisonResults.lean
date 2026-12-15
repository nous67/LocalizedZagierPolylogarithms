import GoncharovEdgeComparisonModel

/-!
# Full number-field statements using the given arithmetic edges

The fields, grading, coalgebra, realization and K-spaces in this file are
parameters. In the depth implication Borel's only input is the rank.
For the joint implication the rank is read directly from the basis in
the volume formula. No comparison between two independently chosen
K-spaces or their bases needs to be added.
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
open ZagierIntegral

variable (F : Type) [Field F] [NumberField F]
    (E : ℕ → Type) [∀ n, AddCommGroup (E n)] [∀ n, Module ℚ (E n)]

namespace EdgeRealization

/-- Read an edge and a graded realization as in the number-field
literature. The edge maps have codomains the actual weight subspaces.
The cut compatibility uses a single common tensor convention. -/
def ofGraded {C : Type} [AddCommGroup C] [Module ℚ C]
    (δ : C →ₗ[ℚ] C ⊗[ℚ] C) (U : ℕ → Submodule ℚ C)
    (ρ : C ≃ₗ[ℚ] Full.V (W F))
    (hcut : ∀ x, fullCut F (ρ x).1 = TensorProduct.congr ρ ρ (δ x))
    (hgrade : ∀ n, 2 ≤ n → (U n).map ρ.toLinearMap =
      ((formal F).weights n).prod (⊥ : Submodule ℚ (Full.G F)))
    (e : ∀ n, E n →ₗ[ℚ] U n)
    (hi : ∀ n, 2 ≤ n → Function.Injective (e n))
    (hk : ∀ n, 2 ≤ n → LinearMap.range (e n) = LinearMap.ker (δ.comp (U n).subtype)) :
    EdgeRealization F E where
  C := C
  δ := δ
  ρ := ρ
  multiplier := 1
  nonzero := one_ne_zero
  cut x := by rw [one_smul,hcut]
  edge n := (U n).subtype.comp (e n)
  exactEdge n hn := by
    refine ⟨Subtype.val_injective.comp (hi n hn),?_⟩
    rw [pulledWeight_eq F ρ n (U n) (hgrade n hn)]
    ext x
    constructor
    · rintro ⟨y,rfl⟩
      have hm : e n y ∈ LinearMap.ker (δ.comp (U n).subtype) := by
        rw [← hk n hn]
        exact ⟨y,rfl⟩
      exact ⟨(e n y).property,hm⟩
    · rintro ⟨hu,hδ⟩
      have hm : (⟨x,hu⟩ : U n) ∈ LinearMap.range (e n) := by
        rw [hk n hn]
        exact hδ
      obtain ⟨y,hy⟩ := hm
      exact ⟨y,congrArg Subtype.val hy⟩

/-- Finiteness in Borel's rank statement must be explicit because
finrank alone returns zero also for infinite-dimensional spaces. -/
def BorelRank : Prop :=
  ∀ n, 2 ≤ n → Module.Finite ℚ (E n) ∧ finrank ℚ (E n) =
    if Even n then nrComplexPlaces F else nrRealPlaces F + nrComplexPlaces F

theorem borelRank_of_volume (r : ∀ j, E (j+2) →ₗ[ℚ] Reg F j)
    (h : ∀ j, BBDR.BorelLaw F j (r j)) : BorelRank F E := by
  intro n hn
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le' hn
  exact ⟨Module.Finite.of_basis (h j).choose,
    (finrank_eq_card_basis (h j).choose).trans (card_places F _)⟩

variable (R : EdgeRealization F E) (h : BorelRank F E)

include R h in
/-- Borel rank with the arithmetic edge determines the dimension in
every weight before any Hodge period is considered. -/
theorem primitive_dimension (j : ℕ) :
    Module.Finite ℚ (LinearMap.ker (primitiveCut F j)) ∧
    finrank ℚ (LinearMap.ker (primitiveCut F j)) = Fintype.card (Place F (j+2)) := by
  have hb := h (j+2) (by omega)
  let e := equivalence F E R j
  exact ⟨(Module.Finite.equiv_iff e).mpr hb.1,
    e.finrank_eq.trans (hb.2.trans (card_places F _).symm)⟩

def comparison (i : ℕ) : GradedComparison F i :=
  graded F E R (fun n hn => (h n hn).1) (fun n hn => (h n hn).2.le) i

end EdgeRealization

/-- Unfold this predicate to inspect the full simultaneous span,
kernel criterion and graded evaluation at every bracket. -/
def DepthAtAllWeights (η : ℝ) : Prop :=
  (∀ i : ℕ, Submodule.span ℚ (Set.range ((formal F).symbols i (η:=η))) = ⊤) ∧
    ∀ n : ℕ, 2 ≤ n → ∀ k : ℕ, ∀ hk : 1 ≤ k,
      (formal F).D n k =
        LinearMap.ker ((formal F).lieCut (degree (n-2)) n k (independent F) (anti F) (jacobi F)) ∧
      ∃ e : (formal F).gr n (k-1) ≃ₗ[ℚ] Shuffle.model (degree (n-2)) n k (formal F).K,
        ∀ x : (formal F).D n k,
        ∀ t : Tree (Fin (n-2+1)) (Module.Dual ℚ (Space (W F))),
        ∀ ht : t.size = k, ∀ hm : t.mass (degree (n-2)) = n,
          Shuffle.evaluate (degree (n-2)) n k (formal F).K hk
            (e (Submodule.Quotient.mk (⟨x.val,by rw [Nat.sub_add_cancel hk]; exact x.property⟩ :
              (formal F).D n (k-1+1)))) ⟨t,ht,hm⟩ =
            (formal F).bracket ((formal F).tests (independent F) (degree (n-2))) t x.val.val

/-- The same K-spaces E n are used in the edge and in the rank.
Only weights at least four require an external Hodge evaluation. -/
theorem goncharov_from_edges (R : EdgeRealization F E)
    (h : EdgeRealization.BorelRank F E)
    (a : ℕ → ℝ) (P : ComplexPeriods) (hP : ∀ i, ComplexClosedFormula i a P)
    (η : ℝ) (hη : 0 < η) : DepthAtAllWeights F η :=
  goncharov_all_weights F η a P hη (EdgeRealization.comparison F E R h) hP

/-- One rational target in each weight suffices for the two implications.
The input on the cycle map consists only of the regulator equality. -/
theorem both_from_edges (R : EdgeRealization F E)
    (r : ∀ j, E (j+2) →ₗ[ℚ] Reg F j) (hb : ∀ j, BBDR.BorelLaw F j (r j))
    (g : ∀ j, BBDR.Quot F j →+ E (j+2))
    (hg : ∀ j, BBDR.RegulatorFormula F j (r j) (g j))
    (a : ℕ → ℝ) (P : ComplexPeriods) (hP : ∀ i, ComplexClosedFormula i a P)
    (η : ℝ) (hη : 0 < η) :
    DepthAtAllWeights F η ∧ ∀ i, BBDR.LocalizedRank F i (g i) η :=
  ⟨goncharov_from_edges F E R (EdgeRealization.borelRank_of_volume F E r hb) a P hP η hη,
    fun i => BBDR.zagier_all_weights F E r g hb hg i η hη⟩

end GoncharovCut.Presentation.Spec
open GoncharovCut.Presentation.Spec
#print axioms EdgeRealization.ofGraded
#print axioms EdgeRealization.borelRank_of_volume
#print axioms EdgeRealization.primitive_dimension
#print axioms EdgeRealization.comparison
#print axioms goncharov_from_edges
#print axioms both_from_edges
