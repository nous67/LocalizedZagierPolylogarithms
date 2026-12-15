import GoncharovLimits
import GoncharovRepresentatives
import GoncharovTranslateSum

/-!
# Injectivity of the scaled equation measure from smooth independence

Average over the common zero-total shifts. Each finite smoothing has
zero coefficients by the pointwise hypothesis. Almost everywhere
convergence on the free product law then recovers the original functions.
-/
noncomputable section
open NumberField Finset Filter MeasureTheory WeightFive.FourierCount Metric
open GlobalSieve MainData DirectLabels DirectLabels.Groups SliceShift SliceMollify FiniteANOVA
open DirectBox (Coord Vec coordOpen)
open scoped Classical Topology ContDiff
namespace GoncharovBox
set_option maxHeartbeats 6400000
set_option synthInstance.maxHeartbeats 340000
set_option synthInstance.maxSize 580
set_option maxRecDepth 3700

section

variable {F : Type} [Field F] [NumberField F] {k m N : ℕ} {d : Coeff F} {R : ℝ} {hr : 0 < R}
    {P : Family (Axis F) (Fin m)} {G : Groups (Fin m) (4*N+2)}
    {e : Fin k ↪ Fin m} {h : (fixedSet e).card < 4*N+2}
    {u : FreeBox P e → ∀ i, ↥(P.Z i)} {ν : Measure (FreeBox P e)}
    (sol : Solution P d G e h u ν)
    (hu : ∀ z i, u z (e i) = z i) (hf : ∀ j ∈ fixedSet e, ∀ z y, u z j = u y j)
    (hZ : P.Z = fun _ => box F R hr) (hp : ∀ i, ∀ x ∈ interior (P.Z i), 0 < P.ρ i x)
    (hs : ∀ i, P.Z i ⊆ (P.μ i).support)
    (μ : Measure ↥(shifts G (fixedSet e) (Coord F))) [μ.IsAddHaarMeasure]
    {J : Type} [Fintype J] (b : J → (InfinitePlace F → ℂ) → ℝ)
    {C : J → Type} [∀ j, Fintype (C j)] (s : ∀ j, C j → Finset (Fin m))
    (g : ∀ j i, (Active e (s j i) → Coord F) → ℝ)
    (hl : ∀ j i, fixedSet e ⊆ s j i) (hn : ∀ j i, (s j i).card ≤ N)
    (hg : ∀ j i, ∀ K ⊆ coordOpen F (Active e (s j i)), IsCompact K → MemLp (g j i) 2 (volume.restrict K))

include sol hu hf hZ hp hs hl hn hg in
theorem zero_smooth (hc : ∀ j, Continuous (b j))
    (hinj : SmoothSlice R hr P d G e u (fun x j => b j (G.coeffRatio d x)))
    (hq : ∀ᵐ z ∂ν, (∑ j, b j (G.coeffRatio d (fill P e u z)) *
        ∑ i, g j i (fun l => freeLog R hr z l.val)) = 0)
    {ε : ℝ} (hε : 0 < ε) (hsix : ε < 1/6) :
    ∀ z : FreeBox P e, freeLog R hr z ∈ ball 0 (1-ε) → ∀ j,
      (∑ i, term e (s j i) G μ ε hε (g j i) (fun l => freeLog R hr z l.val)) = 0 := by
  apply hinj ε hε hsix C s (fun j i => term e (s j i) G μ ε hε (g j i)) hl hn
  · exact fun j i => (smooth_term e (s j i) G μ (g := g j i) (hl j i) (hn j i) hε
      (by rw [← coord_ball F (Active e (s j i))]; exact hg j i)).1
  intro z hz he
  let t : (Σ j, C j) → Finset (Fin m) := fun a => s a.1 a.2
  let f : ∀ a : Σ j, C j, (Active e (t a) → Coord F) → ℝ := fun a => g a.1 a.2
  let r : (Σ j, C j) → (InfinitePlace F → ℂ) → ℝ := fun a => b a.1
  have H : ∀ᵐ y ∂ν, (∑ a, r a (G.coeffRatio d (fill P e u y)) *
      f a (fun l => freeLog R hr y l.val)) = 0 := by
    filter_upwards [hq] with y hy
    rw [Fintype.sum_sigma]
    simp only [Finset.mul_sum] at hy
    exact hy
  have heq := smooth_ratio_sum sol hu hf hZ hp hs μ t f (fun a => hl a.1 a.2)
    (fun a => hn a.1 a.2) (fun a => hg a.1 a.2) hε r H hz he
    (fun a => (hc a.1).continuousAt)
  rw [Fintype.sum_sigma] at heq
  simp only [Finset.mul_sum]
  exact heq

include sol hu hf hZ hp hs hl hn hg in
theorem zero_limit (hc : ∀ j, Continuous (b j))
    (hinj : SmoothSlice R hr P d G e u (fun x j => b j (G.coeffRatio d x)))
    (hq : ∀ᵐ z ∂ν, (∑ j, b j (G.coeffRatio d (fill P e u z)) *
        ∑ i, g j i (fun l => freeLog R hr z l.val)) = 0)
    (hint : ∀ᵐ z ∂FreeLaw P e, freeLog R hr z ∈ ball 0 1)
    {ε : ℕ → ℝ} (hε : ∀ r, 0 < ε r) (ht : Tendsto ε atTop (𝓝 0))
    (hconv : ∀ j i, ∀ᵐ z ∂FreeLaw P e, Tendsto (fun r =>
       term e (s j i) G μ (ε r) (hε r) (g j i) (fun l => freeLog R hr z l.val)) atTop
       (𝓝 (g j i (fun l => freeLog R hr z l.val)))) :
    ∀ᵐ z ∂FreeLaw P e, ∀ j, (∑ i, g j i (fun l => freeLog R hr z l.val)) = 0 := by
  refine ae_all_iff.mpr fun j => ?_
  filter_upwards [hint,ae_all_iff.mpr (hconv j)] with z hz hv
  have hb : ∀ᶠ r in atTop, freeLog R hr z ∈ ball 0 (1 - ε r) := by
    rw [mem_ball_zero_iff] at hz
    filter_upwards [ht.eventually (gt_mem_nhds (by linarith : 0 < 1 - ‖freeLog R hr z‖))] with r hlt
    exact mem_ball_zero_iff.mpr (by change ε r < 1 - ‖freeLog R hr z‖ at hlt; linarith)
  have hv' := tendsto_finset_sum Finset.univ (fun i _ => hv i)
  refine tendsto_nhds_unique hv' (tendsto_const_nhds.congr' ?_)
  filter_upwards [hb,ht.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/6))] with r hball hsmall
  exact (zero_smooth sol hu hf hZ hp hs μ b s g hl hn hg hc hinj hq (hε r) hsmall z hball j).symm

include sol hu hf hZ hp hs in
theorem zero_original (hc : ∀ j, Continuous (b j))
    (hinj : SmoothSlice R hr P d G e u (fun x j => b j (G.coeffRatio d x))) (f : J → FreeBox P e → ℝ)
    (hrep : ∀ j, LogSmall R hr P e ν N (f j))
    (hq : ∀ᵐ z ∂ν, (∑ j, b j (G.coeffRatio d (fill P e u z)) * f j z) = 0) :
    ∀ᵐ z ∂FreeLaw P e, ∀ j, f j z = 0 := by
  unfold LogSmall at hrep
  choose D inst t a hsub hcard ha hv hw using hrep
  letI : ∀ j, Fintype (D j) := inst
  have hq' : ∀ᵐ z ∂ν, (∑ j, b j (G.coeffRatio d (fill P e u z)) *
        ∑ i, a j i (fun l => freeLog R hr z l.val)) = 0 := by
    filter_upwards [hq,ae_all_iff.mpr hv] with z hz heq
    simpa only [heq] using hz
  let μ₀ : Measure ↥(shifts G (fixedSet e) (Coord F)) := Measure.addHaar
  let ε := fun r : ℕ => 1 / ((r:ℝ) + 1)
  have hε : ∀ r, 0 < ε r := fun r => by unfold ε; positivity
  have ht : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hz := zero_limit sol hu hf hZ hp hs μ₀ b t a hsub hcard ha hc hinj hq'
    (free_interior hZ hp) hε ht
    (fun j i => GoncharovBox.free_limit hZ hp μ₀ (t j i) (hsub j i) (hcard j i) (a j i) (ha j i) hε ht)
  filter_upwards [hz,ae_all_iff.mpr hw] with z hzero heq
  exact fun j => (heq j).trans (hzero j)


end

open PeriodCriterion
open ZagierComparison (G)

theorem independence_of_smooth (F : Type) [Field F] [NumberField F] (i : ℕ)
    {η : ℝ} (hη : 0 < η) (R : ℝ) (hr : 0 < R) (d : Coeff F)
    (hinj : SmoothSlices R hr (laws F i R hr) d (G i) (GoncharovFamily.obs F i hη d)) :
    Independence F i hη R hr d := by
  obtain ⟨hz,hs,hp,hP⟩ := laws_spec F i R hr
  intro k e he u hu hf ν sol f hsmall hzero
  exact zero_original sol hu hf hz hp hs (archTest hη F i)
    (fun j => (archTest_smooth hη F i j).continuous)
    (hinj e he u hu hf) f (fun j => logarithmic sol hu hf hz hp hP he (hsmall j)) hzero

end GoncharovBox
#print axioms GoncharovBox.zero_smooth
#print axioms GoncharovBox.zero_limit
#print axioms GoncharovBox.zero_original
#print axioms GoncharovBox.independence_of_smooth
