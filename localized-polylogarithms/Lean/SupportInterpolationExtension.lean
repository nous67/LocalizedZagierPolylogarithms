import SupportInterpolationPeriod
import SupportGeometry

/-!
# Extension on the entire affine slice of fixed label values

A weighted polynomial relation is tested only on solutions with the
remaining labels in the open half cube. Each individual coefficient
vanishes on the whole affine space of the remaining labels, with no
restriction on the target values or their three totals.
-/
noncomputable section
open NumberField DirectBox DirectLabels Filter PeriodCriterion MvPolynomial
open SliceTop (Face)
open scoped Classical Topology
namespace SlicePeriods
set_option maxHeartbeats 3600000
set_option synthInstance.maxHeartbeats 270000
set_option maxRecDepth 3600
variable (F : Type) [Field F] [NumberField F]
    {C σ : Type} [Fintype C] {N : ℕ} (G : Groups C (4*N+2))
    (T : Finset C) (hT : T.card ≤ N) (u : C → Coord F) (hu : ∀ l ∈ T, ‖u l‖ ≤ 1)
    (i : ℕ) {η : ℝ} (hη : 0 < η)

include hT hu

theorem polynomial_extension (φ : (C → Coord F) →ₗ[ℝ] (σ → ℝ))
    (P : Index F i → MvPolynomial σ ℝ)
    (h : ∀ x : C → Coord F, (∀ l ∈ T, x l = u l) → (∀ l ∉ T, ‖x l‖ < 1/2) →
      G.fullEquation (Midpoint.coeff F) (expAll F x) = 0 →
      (∑ j, archTest hη F i j (G.ratio F (expAll F x)) * eval (φ x) (P j)) = 0)
    (z : C → Coord F) (hz : ∀ l ∈ T, z l = u l) (j : Index F i) :
    eval (φ z) (P j) = 0 := by
  obtain ⟨c,v,L,hfix,htot,hn,he⟩ := SupportGeometry.realize G T hT u hu z hz
  suffices hs : eval (φ (c + (1:ℝ) • v + L (SupportGeometry.H G z))) (P j) = 0 by
    rwa [he] at hs
  apply chart_extension F G i hη φ P c v L
  · intro s y
    exact ⟨congrFun (htot s y) Face.a,congrFun (htot s y) Face.b,congrFun (htot s y) Face.c⟩
  · filter_upwards [hn] with p hp
    exact h _ (hfix p.1 p.2) hp

theorem flat_extension (P : Index F i → MvPolynomial (C × Axis F) ℝ)
    (h : ∀ x : C → Coord F, (∀ l ∈ T, x l = u l) → (∀ l ∉ T, ‖x l‖ < 1/2) →
      G.fullEquation (Midpoint.coeff F) (expAll F x) = 0 →
      (∑ j, archTest hη F i j (G.ratio F (expAll F x)) *
        eval (Function.uncurry (flattenAll F x)) (P j)) = 0)
    (z : C → Coord F) (hz : ∀ l ∈ T, z l = u l) (j : Index F i) :
    eval (Function.uncurry (flattenAll F z)) (P j) = 0 :=
  polynomial_extension F G T hT u hu i hη (flatLabels F) P h z hz j

end SlicePeriods
#print axioms SlicePeriods.polynomial_extension
#print axioms SlicePeriods.flat_extension
