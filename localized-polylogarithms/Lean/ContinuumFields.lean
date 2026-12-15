import CellCoercivity

/-!
# Orthogonal cell projections from stability of the component space

A Hilbert space is represented by a finite list of real square-integrable
components. If the component space contains the fiberwise cell averages,
they are the orthogonal projections onto a single closed subspace.
The proof uses variation of the input rather than a choice of a linear
section of the averaging operation.
-/
noncomputable section
open MeasureTheory Finset Filter MarginalControl CellCoercivity
open scoped InnerProductSpace
namespace Continuum
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 180000

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {I : Type*} [Fintype I] {Z : Type*} [MeasurableSpace Z] {μ : Measure Z}

structure Realization (μ : Measure Z) (g : E → Z → I → ℝ) : Prop where
  sq : ∀ x i, MemLp (fun z => g x z i) 2 μ
  energy : ∀ x, (∫ z, sizeSq (g x z) ∂μ) = ‖x‖^2
  add : ∀ x y, ∀ᵐ z ∂μ, g (x+y) z = g x z + g y z
  smul : ∀ (r : ℝ) x, ∀ᵐ z ∂μ, g (r • x) z = r • g x z

namespace Realization
variable {g : E → Z → I → ℝ} (d : Realization μ g)
include d

theorem sub (x y : E) : ∀ᵐ z ∂μ, ∀ i, g (x-y) z i = g x z i - g y z i := by
  filter_upwards [d.add x (-y), d.smul (-1) y] with z ha hs i
  simp only [neg_one_smul] at hs
  rw [sub_eq_add_neg, ha, hs, Pi.add_apply, Pi.neg_apply, sub_eq_add_neg]

theorem pairing (x y : E) :
    inner ℝ x y = ∫ z, ∑ i, g x z i * g y z i ∂μ := by
  have hi : Integrable (fun z => ∑ i, g x z i * g y z i) μ :=
    integrable_finset_sum _ fun i _ => (d.sq x i).integrable_mul (d.sq y i)
  have hs : Integrable (fun z => sizeSq (g x z) + sizeSq (g y z)) μ :=
    (integrable_size (d.sq x)).add (integrable_size (d.sq y))
  have he : ‖x-y‖^2 = ‖x‖^2 + ‖y‖^2 - 2 * ∫ z, ∑ i, g x z i * g y z i ∂μ := by
    rw [← d.energy, ← d.energy x, ← d.energy y, ← integral_const_mul,
      ← integral_add (integrable_size (d.sq x)) (integrable_size (d.sq y)),
      ← integral_sub hs (hi.const_mul _)]
    apply integral_congr_ae
    filter_upwards [d.sub x y] with z hz
    simp only [sizeSq, hz, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact sum_congr rfl fun i _ => by ring
  rw [norm_sub_sq_real] at he
  linarith only [he]

theorem pull {W : Type*} [MeasurableSpace W] {ν : Measure W} {e : W ≃ᵐ Z}
    (he : MeasurePreserving e ν μ) : Realization ν (fun x w => g x (e w)) where
  sq := fun x i => (d.sq x i).comp_measurePreserving he
  energy := fun x => (he.integral_comp' (fun z => sizeSq (g x z))).trans (d.energy x)
  add := fun x y => he.quasiMeasurePreserving.ae (d.add x y)
  smul := fun r x => he.quasiMeasurePreserving.ae (d.smul r x)

end Realization

variable {X Y A : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {m : Measure X} {ν : Measure Y} [IsFiniteMeasure m] [IsFiniteMeasure ν]
    [Fintype A] {g : E → Y × X → I → ℝ}

def IsAverage (m : Measure X) (ν : Measure Y) (g : E → Y × X → I → ℝ)
    (c : X → A) (x y : E) :=
  ∀ᵐ z ∂ν.prod m, ∀ i, g y z i = mean m c (fun r => g x (z.1,r) i) (c z.2)

theorem orthogonal (d : Realization (ν.prod m) g) {c : X → A}
    (hc : ∀ a, MeasurableSet (c ⁻¹' {a})) (hp : ∀ a, 0 < m.real (c ⁻¹' {a}))
    {x y u v : E} (hx : IsAverage m ν g c x y) (hu : IsAverage m ν g c u v) :
    inner ℝ (x-y) v = 0 := by
  have hw (i : I) : Integrable (fun z => g (x-y) z i * g v z i) (ν.prod m) :=
    (d.sq (x-y) i).integrable_mul (d.sq v i)
  rw [d.pairing, integral_finset_sum _ (fun i _ => hw i)]
  refine sum_eq_zero fun i _ => ?_
  refine cancel_prod c hc hp (fun z => g x z i) ((d.sq x i).integrable (by norm_num))
    (fun w a => mean m c (fun r => g u (w,r) i) a)
    _ (hw i) ?_
  filter_upwards [hx,hu,d.sub x y] with z hy hv hs
  rw [hs i, hy i, hv i, mul_comm]

/-- The orthogonal complement of the span of all averaging residuals. -/
abbrev space (m : Measure X) (ν : Measure Y) (g : E → Y × X → I → ℝ)
    (c : X → A) : Submodule ℝ E :=
  (Submodule.span ℝ {z | ∃ x y, IsAverage m ν g c x y ∧ x-y=z})ᗮ

theorem projection [CompleteSpace E] (d : Realization (ν.prod m) g) {c : X → A}
    (hc : ∀ a, MeasurableSet (c ⁻¹' {a})) (hp : ∀ a, 0 < m.real (c ⁻¹' {a}))
    (closed : ∀ x, ∃ y, IsAverage m ν g c x y) (x : E) :
    IsAverage m ν g c x ((space m ν g c).starProjection x) := by
  obtain ⟨y,hy⟩ := closed x
  let R := {z | ∃ u v, IsAverage m ν g c u v ∧ u-v=z}
  have hm : y ∈ (Submodule.span ℝ R)ᗮ := by
    rw [Submodule.mem_orthogonal]
    have hsub : Submodule.span ℝ R ≤ (Submodule.span ℝ {y})ᗮ := by
      rw [Submodule.span_le]
      rintro _ ⟨u,v,hu,rfl⟩
      exact Submodule.mem_orthogonal_singleton_iff_inner_left.mpr (orthogonal d hc hp hu hy)
    intro v hv
    exact (Submodule.mem_orthogonal' _ _).mp (hsub hv) _ (Submodule.subset_span (Set.mem_singleton _))
  have hr : x-y ∈ (Submodule.span ℝ R)ᗮᗮ :=
    (Submodule.le_orthogonal_orthogonal _) (Submodule.subset_span ⟨x,y,hy,rfl⟩)
  have he : (space m ν g c).starProjection x = y :=
    Submodule.eq_starProjection_of_mem_orthogonal hm hr
  rw [he]
  exact hy

end Continuum
#print axioms Continuum.Realization.sub
#print axioms Continuum.Realization.pairing
#print axioms Continuum.Realization.pull
#print axioms Continuum.orthogonal
#print axioms Continuum.projection
