import GoncharovCofree

/-!
# Passing from an edge map to lifts of lines

In a fixed weight write U for the weight space, viewed inside C.
It suffices to know the edge map into C, its injectivity, and its image.
The projection required by the line test is obtained by choosing a
linear retraction of the edge. The values relevant to the test are
independent of that choice.

All statements in this file hold for arbitrary rational vector spaces.
No finiteness of the weight space or of the primitive part is used.
-/
noncomputable section
open scoped Classical TensorProduct
set_option maxHeartbeats 5800000
set_option synthInstance.maxHeartbeats 470000
set_option synthInstance.maxSize 900
set_option maxRecDepth 4100

namespace GoncharovCut.Cofree

variable {C E D : Type*} [AddCommGroup C] [Module ℚ C] [AddCommGroup E]
    [Module ℚ E] [AddCommGroup D] [Module ℚ D]
    (δ : C →ₗ[ℚ] D) (U : Submodule ℚ C) (e : E →ₗ[ℚ] C)

/-- The input for a fixed weight in the edge form of the comparison. -/
structure EdgeExact : Prop where
  injective : Function.Injective e
  image : LinearMap.range e = U ⊓ LinearMap.ker δ

namespace EdgeExact

variable (h : EdgeExact δ U e)

include h in
theorem exists_retraction : ∃ p : C →ₗ[ℚ] E, p.comp e = LinearMap.id :=
  e.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr h.injective)

include h in
theorem image_iff (x : C) : (∃ y, e y = x) ↔ x ∈ U ∧ δ x = 0 := by
  change x ∈ LinearMap.range e ↔ _
  rw [h.image]
  rfl

include h in
theorem edge_mem (x : E) : e x ∈ U ∧ δ (e x) = 0 :=
  (image_iff δ U e h (e x)).mp ⟨x,rfl⟩

/-- The edge, with codomain restricted to the weight space. -/
def weightEdge : E →ₗ[ℚ] U := e.codRestrict U (fun x => (edge_mem δ U e h x).1)

theorem weightEdge_apply (x : E) : (weightEdge δ U e h x).val = e x := rfl

/-- A retraction, restricted to the required homogeneous summand. -/
def projection : U →ₗ[ℚ] E :=
  (exists_retraction δ U e h).choose.comp U.subtype

theorem projection_edge (x : E) :
    projection δ U e h (weightEdge δ U e h x) = x :=
  LinearMap.congr_fun (exists_retraction δ U e h).choose_spec x

variable (p : U →ₗ[ℚ] E)
  (hp : ∀ x, p (weightEdge δ U e h x) = x)

include hp in
theorem edge_retraction (x : U) (hx : δ x.val = 0) :
    e (p x) = x.val := by
  obtain ⟨y,hy⟩ := (image_iff δ U e h x.val).mpr ⟨x.property,hx⟩
  have hxy : weightEdge δ U e h y = x := Subtype.ext hy
  rw [← hxy,hp,weightEdge_apply]

include hp in
theorem retraction_eq_on_kernel (x : U) (hx : δ x.val = 0) :
    p x = projection δ U e h x := by
  apply h.injective
  rw [edge_retraction δ U e h p hp x hx,
    edge_retraction δ U e h _ (projection_edge δ U e h) x hx]

include hp in
theorem unique_lift {V : Type*} [AddCommGroup V] [Module ℚ V] (g : V →ₗ[ℚ] E)
    (f : V →ₗ[ℚ] U) :
    (δ.comp U.subtype).comp f = 0 ∧ p.comp f = g ↔
      f = (weightEdge δ U e h).comp g := by
  constructor
  · rintro ⟨hf,hg⟩
    apply LinearMap.ext
    intro x
    have he : p (f x) = g x := LinearMap.congr_fun hg x
    rw [LinearMap.comp_apply,← he]
    exact Subtype.ext (edge_retraction δ U e h p hp (f x) (LinearMap.congr_fun hf x)).symm
  · intro hf
    rw [hf]
    constructor
    · apply LinearMap.ext
      intro x
      exact (edge_mem δ U e h (g x)).2
    · apply LinearMap.ext
      intro x
      exact hp (g x)

include hp in
theorem line_lifts_of_retraction : LineLifts (δ.comp U.subtype) p := by
  intro g
  refine ⟨(weightEdge δ U e h).comp g,?_,?_⟩
  · exact (unique_lift δ U e h p hp g _).mpr rfl
  · intro f hf
    exact (unique_lift δ U e h p hp g f).mp hf

theorem line_lifts : LineLifts (δ.comp U.subtype) (projection δ U e h) :=
  line_lifts_of_retraction δ U e h _ (projection_edge δ U e h)

/-- The constructed equivalence carries the given edge to the identity.
This identifies the map itself, beyond a dimension equality. -/
theorem edge_inverse (x : E) :
    (primitiveEquiv (δ.comp U.subtype) (projection δ U e h)
      (line_lifts δ U e h)).symm x =
      ⟨weightEdge δ U e h x, (edge_mem δ U e h x).2⟩ := by
  rw [LinearEquiv.symm_apply_eq]
  exact (projection_edge δ U e h x).symm

include h in
/-- A nonzero common rescaling of the cut leaves the comparison valid.
This covers opposite sign conventions and scaled antisymmetrization. -/
theorem scale (a : ℚ) (ha : a ≠ 0) : EdgeExact (a • δ) U e := by
  refine ⟨h.injective,?_⟩
  have hm : LinearMap.ker (a • δ) = LinearMap.ker δ := by
    ext x
    rw [LinearMap.mem_ker,LinearMap.mem_ker,LinearMap.smul_apply]
    exact smul_eq_zero.trans (or_iff_right ha)
  rw [hm,h.image]

end EdgeExact
end GoncharovCut.Cofree
open GoncharovCut.Cofree
#print axioms EdgeExact.exists_retraction
#print axioms EdgeExact.image_iff
#print axioms EdgeExact.projection_edge
#print axioms EdgeExact.retraction_eq_on_kernel
#print axioms EdgeExact.unique_lift
#print axioms EdgeExact.line_lifts
#print axioms EdgeExact.edge_inverse
#print axioms EdgeExact.scale
