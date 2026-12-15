import SliceAnalyticChainCompare

/-!
# Pointwise comparison of germs

The equation need only hold near the base point for each fixed total.
The neighborhoods may depend on that total. Analytic continuation inside
one admissible ball gives the simultaneous equations used in comparison.
-/
noncomputable section
open SliceTop MvPolynomial Filter Metric
open scoped Classical Topology
namespace SliceAnalytic
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 230000

variable {J I : Type*} {N : ℕ} [Fintype J] [Fintype I]

theorem admissible_near (x : J → ℂ) (hx : ∀ i, x i ∈ Complex.slitPlane ∧ ‖x i‖ < 1) :
    ∃ U : Set (J → ℂ), x ∈ U ∧ IsOpen U ∧ IsConnected U ∧ Admissible U := by
  have h : ∀ᶠ z in 𝓝 x, ∀ i, z i ∈ Complex.slitPlane ∧ ‖z i‖ < 1 := by
    refine eventually_all.mpr fun i => ?_
    have ht : Tendsto (fun z : J → ℂ => z i) (𝓝 x) (𝓝 (x i)) :=
      (continuous_apply i).continuousAt
    exact (ht.eventually (Complex.isOpen_slitPlane.eventually_mem (hx i).1)).and
      (ht.norm.eventually (gt_mem_nhds (hx i).2))
  obtain ⟨ε,he,hε⟩ := Metric.eventually_nhds_iff.mp h
  exact ⟨ball x ε,mem_ball_self he,isOpen_ball,isConnected_ball he,fun _ hz => hε hz⟩

theorem relation_analytic (x : J → ℂ) (hx : ∀ i, x i ∈ Complex.slitPlane ∧ ‖x i‖ < 1)
    (p : I → Place J) (r : I → Fin N) (a b t : J → ℂ)
    (Q : Totals J ℂ) (P : I → Totals J ℂ) :
    AnalyticAt ℂ (relation p r a b t Q P) x := by
  obtain ⟨U,hx,ho,_,hu⟩ := admissible_near x hx
  exact relation_on ho hu p r a b t Q P x hx

theorem corrected_germ (x : J → ℂ) (hx : ∀ i, x i ∈ Complex.slitPlane ∧ ‖x i‖ < 1)
    {T : Set (J → ℂ)} (hT : Determines T)
    (p : I → Place J) (r : I → Fin N)
    (hmain : Function.Injective (fun i => ((p i).main,r i)))
    (hother : ∀ i j, (p i).other ≠ some (p j).main)
    (a b : J → ℂ) (Q : Totals J ℂ) (P : I → Totals J ℂ)
    (h : ∀ t ∈ T, ∀ᶠ z in 𝓝 x,
      eval (values a b t (point N z)) Q +
        ∑ i, eval (Sum.elim t (point N z)) ((p i).corrected (r i)) *
          eval (values a b t (point N z)) (P i) = 0) :
    Q = 0 ∧ ∀ i, P i = 0 := by
  obtain ⟨U,hx,ho,hc,hu⟩ := admissible_near x hx
  apply corrected ho hc hu hT p r hmain hother a b Q P
  intro t ht z hz
  have he : relation p r a b t Q P =ᶠ[𝓝 x] (fun _ => 0) := h t ht
  exact (relation_on ho hu p r a b t Q P).eqOn_of_preconnected_of_eventuallyEq
    analyticOnNhd_const hc.isPreconnected hx he hz

end SliceAnalytic
#print axioms SliceAnalytic.admissible_near
#print axioms SliceAnalytic.relation_analytic
#print axioms SliceAnalytic.corrected_germ
