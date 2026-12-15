import Mathlib.RepresentationTheory.Homological.GroupHomology.Functoriality
import GoncharovRelations

/-!
# The stabilization cokernel and the bound on full primitives

We use rational group homology in degree 2n−1 with trivial coefficients.
The domain of stabilization uses a vector space of dimension n−1 and
the codomain adds a single coordinate. The cokernel models relative
homology here by the injectivity in KRS Proposition 5.4(i).

The external data are generators of that cokernel as in Proposition
5.4(iii) and a map from absolute homology that kills stabilization and
covers the full primitives as in Theorems 5.7(2), 5.12 and Corollary 7.13.
We use neither independence of the generators nor injectivity of the
induced map. These KRS results are not proved here.
-/
noncomputable section
open scoped Classical
open PeriodCriterion
set_option maxHeartbeats 3100000
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 850
set_option maxRecDepth 3800

namespace GoncharovHomology
open CategoryTheory

variable (F : Type) [Field F] (n : ℕ)

abbrev V := Fin (n-1) → F
abbrev Small := V F n ≃ₗ[F] V F n
abbrev Large := (V F n × F) ≃ₗ[F] (V F n × F)

/-- The block diagonal inclusion with last entry one. -/
def block : Small F n →* Large F n where
  toFun u := u.prodCongr (LinearEquiv.refl F F)
  map_one' := by ext x <;> rfl
  map_mul' _ _ := by ext x <;> rfl

theorem block_apply (u : Small F n) (x : V F n) (a : F) :
    block F n u (x,a) = (u x,a) := rfl

theorem block_injective : Function.Injective (block F n) := by
  intro u v huv
  apply LinearEquiv.ext
  intro x
  exact congrArg (fun e : Large F n => (e (x,0)).1) huv

abbrev H (G : Type) [Group G] (k : ℕ) := ↥(groupHomology (Rep.trivial ℚ G ℚ) k)

def induced {G G' : Type} [Group G] [Group G'] (f : G →* G') (k : ℕ) :
    H G k →ₗ[ℚ] H G' k :=
  (groupHomology.map (A := Rep.trivial ℚ G ℚ) (B := Rep.trivial ℚ G' ℚ)
    f (𝟙 (Rep.trivial ℚ G ℚ)) k).hom

abbrev Previous := H (Small F n) (2*n-1)
abbrev Absolute := H (Large F n) (2*n-1)

def stabilize : Previous F n →ₗ[ℚ] Absolute F n :=
  induced (block F n) (2*n-1)

abbrev Coker := Absolute F n ⧸ LinearMap.range (stabilize F n)

def project : Absolute F n →ₗ[ℚ] Coker F n :=
  (LinearMap.range (stabilize F n)).mkQ

theorem project_stabilize (x : Previous F n) : project F n (stabilize F n x) = 0 :=
  (Submodule.Quotient.mk_eq_zero _).mpr ⟨x,rfl⟩

/-- Only spanning is required of the absolute classes indexed by places. -/
def BorelYang : Prop :=
  ∃ x : Place F n → Absolute F n,
    Submodule.span ℚ (Set.range (fun σ => project F n (x σ))) = ⊤

theorem coker_bound [NumberField F] (h : BorelYang F n) :
    Module.Finite ℚ (Coker F n) ∧ Module.finrank ℚ (Coker F n) ≤ Fintype.card (Place F n) := by
  obtain ⟨x,hx⟩ := h
  exact ⟨⟨Submodule.fg_def.mpr ⟨_,Set.finite_range _,hx⟩⟩,finrank_le_of_span_eq_top hx⟩

section
variable {D : Type} [AddCommGroup D] [Module ℚ D]
    (e : Absolute F n →ₗ[ℚ] D) (he : ∀ x, e (stabilize F n x) = 0)

include he in
theorem descends : ∃ g : Coker F n →ₗ[ℚ] D, ∀ x, g (project F n x) = e x := by
  have h : LinearMap.range (stabilize F n) ≤ LinearMap.ker e := by
    rintro _ ⟨x,rfl⟩
    exact LinearMap.mem_ker.mpr (he x)
  exact ⟨(LinearMap.range (stabilize F n)).liftQ e h,fun _ => rfl⟩

include he in
theorem image_bound [NumberField F] (h : BorelYang F n) {U : Type}
    [AddCommGroup U] [Module ℚ U] (f : U →ₗ[ℚ] D) (hf : Function.Injective f)
    (hc : ∀ u, ∃ x, e x = f u) :
    Module.Finite ℚ U ∧ Module.finrank ℚ U ≤ Fintype.card (Place F n) := by
  obtain ⟨g,hg⟩ := descends F n e he
  obtain ⟨hfin,hr⟩ := coker_bound F n h
  letI := hfin
  let t : U →ₗ[ℚ] LinearMap.range g := f.codRestrict _ (by
    intro u
    obtain ⟨x,hx⟩ := hc u
    exact ⟨project F n x,(hg x).trans hx⟩)
  have ht : Function.Injective t := fun _ _ ht => hf (congrArg Subtype.val ht)
  exact ⟨Module.Finite.of_injective t ht,
    (LinearMap.finrank_le_finrank_of_injective ht).trans (g.finrank_range_le.trans hr)⟩

end
end GoncharovHomology
#print axioms GoncharovHomology.stabilize
#print axioms GoncharovHomology.coker_bound
#print axioms GoncharovHomology.image_bound

namespace GoncharovCut.Presentation.Spec
open GoncharovHomology
variable (F : Type) [Field F] [NumberField F]

/-- Conditions on the composite of absolute-to-relative homology with
the canonical map to the formal quotient. The target is the whole
quotient. Coverage is tested on weight-n classes with trivial full cut. -/
structure HomologyComparison (n : ℕ) where
  edge : Absolute F n →ₗ[ℚ] Space (W F)
  kills : ∀ x, edge (stabilize F n x) = 0
  covers : ∀ y ∈ (formal F).weights n, fullCut F y = 0 → ∃ x, edge x = y

theorem homology_bound (j : ℕ) (h : BorelYang F (j+2))
    (T : HomologyComparison F (j+2)) :
    Module.Finite ℚ (LinearMap.ker (primitiveCut F j)) ∧
    Module.finrank ℚ (LinearMap.ker (primitiveCut F j)) ≤ Fintype.card (Place F (j+2)) := by
  let f := ((formal F).K (j+2)).subtype.comp (LinearMap.ker (primitiveCut F j)).subtype
  refine image_bound F (j+2) T.edge T.kills h f ?_ ?_
  · exact Subtype.val_injective.comp Subtype.val_injective
  · intro y
    exact T.covers y.val.val y.val.property.1 (LinearMap.mem_ker.mp y.property)

/-- The rational primitive bound through weight i+2. Neither a regulator
nor a period formula is used here. -/
theorem primitiveBound_of_homology (i : ℕ)
    (h : ∀ j, j ≤ i → BorelYang F (j+2))
    (T : ∀ j, j ≤ i → HomologyComparison F (j+2)) : PrimitiveBound F i :=
  fun j hj => homology_bound F j (h j hj) (T j hj)

end GoncharovCut.Presentation.Spec
#print axioms GoncharovCut.Presentation.Spec.homology_bound
#print axioms GoncharovCut.Presentation.Spec.primitiveBound_of_homology
