import FiniteANOVASolution
import DirectBoxInterior

/-!
# Interior support of the midpoint measure

A continuous function vanishing almost everywhere on the solution
measure vanishes at every solution with interior free coordinates.
Thus, inside the free box, support is exactly the zero set of the
equation. The prescribed coordinates may be boundary points.
-/
noncomputable section
open NumberField Finset Filter MeasureTheory WeightFive.FourierCount Metric
open GlobalSieve MainData DirectLabels DirectLabels.Groups HeadGeometry JointPhysical
open scoped Classical Topology
namespace FiniteANOVA
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 320

variable {k m r : ℕ} {F : Type} [Field F] [NumberField F]
  {P : Family (Axis F) (Fin m)} {G : Groups (Fin m) r}
  {e : Fin k ↪ Fin m} {h : (fixedSet e).card < r}
  {u : FreeBox P e → ∀ j, ↥(P.Z j)} {ν : Measure (FreeBox P e)}
  (sol : Solution P (Midpoint.coeff F) G e h u ν)
  (hP : ∀ j, ∀ y ∈ P.Z j, ∀ v, mixedEmbedding.normAtPlace v (TileApprox.chart F y) ≠ 0)
  (hs : ∀ j, P.Z j ⊆ (P.μ j).support)
  (hp : ∀ j, ∀ y ∈ interior (P.Z j), 0 < P.ρ j y)
  (hu : ∀ z i, u z (e i) = z i)
  {x : FreeBox P e} (hx : ∀ i, (x i).val ∈ interior (P.Z (e i)))
  (he : G.fullEquation (Midpoint.coeff F) (fill P e u x) = 0)

include sol hP hs hp hu hx

include he in
theorem Solution.vanish_interior {g : FreeBox P e → ℝ} (hc : Continuous g)
    (hz : ∀ᵐ z ∂ν, g z = 0) : g x = 0 := by
  let f := extendFree P e (fun z => |g z|)
  have hf : ContinuousOn f (Set.univ.pi P.Z) := extendFree_cont P e hc.abs
  have hn (z) : 0 ≤ f z := by
    unfold f extendFree
    split
    · exact abs_nonneg _
    · exact le_rfl
  have hf' (z) : f (fill P e u z) = |g z| := extendFree_fill P e u hu _ z
  have hy : ∀ j ∉ fixedSet e, fill P e u x j ∈ interior (P.Z j) := by
    intro j hj
    have hm : j ∈ univ.map e := by
      by_contra hn
      exact hj (mem_sdiff.mpr ⟨mem_univ _,hn⟩)
    obtain ⟨i,_,rfl⟩ := mem_map.mp hm
    simpa only [fill,hu] using hx i
  have hz' : G.density (fixedSet e) h P (Midpoint.coeff F) f (fill P e u x) = 0 := by
    rw [← sol.evaluate f hf x]
    apply integral_eq_zero_of_ae
    filter_upwards [hz] with z hzg
    rw [hf',hzg,abs_zero,Pi.zero_apply]
  have hh := G.detect_interior (fixedSet e) h P f hP hs hp hf hn
    (fill_mem P e u x) (fun _ _ => rfl) hy he hz'
  rwa [hf',abs_eq_zero] at hh

include he in
theorem Solution.interior_support : x ∈ ν.support := by
  by_contra hnot
  obtain ⟨ε,hε,hzero⟩ := nhds_basis_ball.notMem_measureSupport.mp hnot
  let g : FreeBox P e → ℝ := fun z => max (ε - dist z x) 0
  have hc : Continuous g := by unfold g; fun_prop
  have hz : ∀ᵐ z ∂ν, g z = 0 := by
    have hne : ∀ᵐ z ∂ν, z ∉ ball x ε := by simpa only [ae_iff,not_not] using hzero
    filter_upwards [hne] with z hz
    exact max_eq_right (sub_nonpos.mpr (le_of_not_gt hz))
  have hh := sol.vanish_interior hP hs hp hu hx he hc hz
  simp only [g,dist_self,sub_zero,max_eq_left hε.le, hε.ne'] at hh

theorem Solution.interior_support_iff (hf : ∀ j ∈ fixedSet e, ∀ z y, u z j = u y j) :
    x ∈ ν.support ↔ G.fullEquation (Midpoint.coeff F) (fill P e u x) = 0 := by
  refine ⟨?_,sol.interior_support hP hs hp hu hx⟩
  have hc := (G.fullEquation_continuous (Midpoint.coeff F)).comp (fill_closed P e u hu hf x).continuous
  exact fun hmem => Measure.support_subset_of_isClosed (isClosed_eq hc continuous_const)
    sol.supported hmem

end FiniteANOVA
#print axioms FiniteANOVA.Solution.vanish_interior
#print axioms FiniteANOVA.Solution.interior_support
#print axioms FiniteANOVA.Solution.interior_support_iff
