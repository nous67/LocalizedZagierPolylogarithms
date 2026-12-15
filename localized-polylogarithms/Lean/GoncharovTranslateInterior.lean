import FiniteANOVASolution
import DirectBoxInterior

/-!
# Interior support for arbitrary admissible signed triples

The Archimedean witness is the remaining head on the third product.
The local singular series is positive by the coprimality and norm-two
conditions on the coefficients.
-/
noncomputable section
open NumberField Finset Filter MeasureTheory WeightFive.FourierCount Metric
open NumberField.mixedEmbedding (mixedSpace normAtPlace)
open GlobalSieve MainData DirectLabels DirectLabels.Groups HeadGeometry JointPhysical
open scoped Classical Topology
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 220000
set_option synthInstance.maxSize 430

namespace DirectLabels.Groups

variable {C : Type} [Fintype C] {r : ℕ} (G : Groups C r) (T : Finset C)
  (h : T.card < r)
  {F : Type} [Field F] [NumberField F] (P : Family (Axis F) C)
  (d : Coeff F) (f : (C → Vec F) → ℝ)
  (hP : ∀ i : C, ∀ y ∈ P.Z i, ∀ ν, normAtPlace ν (TileApprox.chart F y) ≠ 0)
  (hs : ∀ i, P.Z i ⊆ (P.μ i).support)
  (hp : ∀ i, ∀ x ∈ interior (P.Z i), 0 < P.ρ i x)
  (hf : ContinuousOn f (Set.univ.pi P.Z)) (hn : ∀ z, 0 ≤ f z)

include hP hs hp hf hn in
theorem coeff_density_of_witness {x : C → Vec F} (hx : x ∈ Set.univ.pi P.Z) (p : G.Params T F)
    (hi : p ∈ interior (domain P (G.x T h) (G.y T h) (G.z T h)))
    (hr : G.solved T d x p ∈ interior (P.Z (G.z T h).head))
    (hw : 0 < f (G.paste T h x (JointDelta.tuple p (G.solved T d x p)))) :
    0 < G.density T h P d f x := by
  letI hμ (i : C) : IsProbabilityMeasure (P.μ i) := P.prob _
  have hser : 0 < (series d).re :=
    (LocalEuler.singular_series F d.ne d.ab d.ac d.bc d.two).1
  have hmaps : Set.MapsTo (fun u : G.Params T F => (x,u))
      (domain P (G.x T h) (G.y T h) (G.z T h)) (G.region T h P) := fun _ hq => ⟨hx,hq⟩
  have hco : Continuous (fun u : G.Params T F => (x,u)) := continuous_const.prodMk continuous_id
  have hc := (G.densityAt_continuous T h P d f hP hf).comp hco.continuousOn hmaps
  change ContinuousOn (G.densityAt T h P d f x)
      (domain P (G.x T h) (G.y T h) (G.z T h)) at hc
  have hm (q : G.Params T F) :
      (G.densityAt T h P d f x q).re =
        |(action (G.third T d x q)).det|⁻¹ * P.ρ (G.z T h).head (G.solved T d x q) *
        (series d).re * f (G.paste T h x (JointDelta.tuple q (G.solved T d x q))) := by
    simp only [densityAt,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,mul_zero,add_zero,sub_zero]
  have ht := interior_subset hi
  have hz : (action (G.third T d x p)).det ≠ 0 :=
    JointDelta.det_ne _ (G.third_valid T h P d hP (x,p) ⟨hx,ht⟩)
  refine DirectBox.nested_positive
    (Measure.pi fun j => P.μ ((G.x T h).tail j)) (Measure.pi fun j => P.μ ((G.y T h).tail j))
    (Measure.pi fun j => P.μ ((G.z T h).tail j)) (P.μ (G.x T h).head) (P.μ (G.y T h).head)
    (compact P (G.x T h)) (compact P (G.y T h)) (compact P (G.z T h)) (P.compact _) (P.compact _)
    (tail_ae P (G.x T h)) (tail_ae P (G.y T h)) (tail_ae P (G.z T h))
    (GridIntegral.ae_support P _) (GridIntegral.ae_support P _)
    (G.densityAt T h P d f x) hc ?_ p hi ?_ ?_
  · intro q
    rw [hm]
    exact mul_nonneg (mul_nonneg (mul_nonneg (inv_nonneg.mpr (abs_nonneg _))
      (WeightedDensity.nonneg _ _ _)) hser.le) (hn _)
  · have aux {k : ℕ} (a : PairedOne.Labels C k) (t : Tail F k) (hmem : t ∈ support P a) :
        t ∈ (Measure.pi fun j => P.μ (a.tail j)).support :=
      DirectBox.support_pi _ _ fun j => hs _ (Set.mem_univ_pi.mp hmem j)
    exact DirectBox.support_prod (aux _ _ ht.1) (DirectBox.support_prod (aux _ _ ht.2.1)
      (DirectBox.support_prod (aux _ _ ht.2.2.1) (DirectBox.support_prod
        (hs _ ht.2.2.2.1) (hs _ ht.2.2.2.2))))
  · rw [hm]
    exact mul_pos (mul_pos (mul_pos (inv_pos.mpr (abs_pos.mpr hz)) (hp _ _ hr))
      hser) hw

include hP hs hp hf hn in
theorem coeff_density_positive {x y : C → Vec F} (hx : x ∈ Set.univ.pi P.Z)
    (he : ∀ i ∈ T, y i = x i) (hy : ∀ i ∉ T, y i ∈ interior (P.Z i))
    (heq : G.fullEquation d y = 0) (hw : 0 < f y) :
    0 < G.density T h P d f x := by
  obtain ⟨h₁,h₂⟩ := G.recover_interior T h P y hy
  have h₃ := G.recover_solved T h P d hP hx he hy heq
  refine G.coeff_density_of_witness T h P d f hP hs hp hf hn hx _ h₁ ?_ ?_
  · rwa [h₃]
  · rwa [h₃,G.recover_eq T h he]

include hP hs hp hf hn in
theorem coeff_detect_interior {x y : C → Vec F} (hx : x ∈ Set.univ.pi P.Z)
    (he : ∀ i ∈ T, y i = x i) (hy : ∀ i ∉ T, y i ∈ interior (P.Z i))
    (heq : G.fullEquation d y = 0)
    (hz : G.density T h P d f x = 0) : f y = 0 := by
  by_contra hne
  exact (G.coeff_density_positive T h P d f hP hs hp hf hn hx he hy heq
    (lt_of_le_of_ne (hn _) (Ne.symm hne))).ne' hz

end DirectLabels.Groups

namespace FiniteANOVA

variable {k m r : ℕ} {F : Type} [Field F] [NumberField F]
  {P : Family (Axis F) (Fin m)} {G : Groups (Fin m) r}
  {e : Fin k ↪ Fin m} {h : (fixedSet e).card < r}
  {u : FreeBox P e → ∀ j, ↥(P.Z j)} {ν : Measure (FreeBox P e)}
  {d : Coeff F} (sol : Solution P d G e h u ν)
  (hP : ∀ j, ∀ y ∈ P.Z j, ∀ v, mixedEmbedding.normAtPlace v (TileApprox.chart F y) ≠ 0)
  (hs : ∀ j, P.Z j ⊆ (P.μ j).support)
  (hp : ∀ j, ∀ y ∈ interior (P.Z j), 0 < P.ρ j y)
  (hu : ∀ z i, u z (e i) = z i)
  {x : FreeBox P e} (hx : ∀ i, (x i).val ∈ interior (P.Z (e i)))
  (he : G.fullEquation d (fill P e u x) = 0)

include sol hP hs hp hu hx

include he in
theorem Solution.coeff_vanish_interior {g : FreeBox P e → ℝ} (hc : Continuous g)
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
  have hz' : G.density (fixedSet e) h P d f (fill P e u x) = 0 := by
    rw [← sol.evaluate f hf x]
    apply integral_eq_zero_of_ae
    filter_upwards [hz] with z hzg
    rw [hf',hzg,abs_zero,Pi.zero_apply]
  have hh := G.coeff_detect_interior (fixedSet e) h P d f hP hs hp hf hn
    (fill_mem P e u x) (fun _ _ => rfl) hy he hz'
  rwa [hf',abs_eq_zero] at hh

include he in
theorem Solution.coeff_interior_support : x ∈ ν.support := by
  by_contra hnot
  obtain ⟨ε,hε,hzero⟩ := nhds_basis_ball.notMem_measureSupport.mp hnot
  let g : FreeBox P e → ℝ := fun z => max (ε - dist z x) 0
  have hc : Continuous g := by unfold g; fun_prop
  have hz : ∀ᵐ z ∂ν, g z = 0 := by
    have hne : ∀ᵐ z ∂ν, z ∉ ball x ε := by simpa only [ae_iff,not_not] using hzero
    filter_upwards [hne] with z hz
    exact max_eq_right (sub_nonpos.mpr (le_of_not_gt hz))
  have hh := sol.coeff_vanish_interior hP hs hp hu hx he hc hz
  simp only [g,dist_self,sub_zero,max_eq_left hε.le, hε.ne'] at hh

end FiniteANOVA

#print axioms DirectLabels.Groups.coeff_density_positive
#print axioms DirectLabels.Groups.coeff_detect_interior
#print axioms FiniteANOVA.Solution.coeff_interior_support

