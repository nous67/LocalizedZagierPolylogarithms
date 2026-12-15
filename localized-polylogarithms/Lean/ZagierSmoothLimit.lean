import ZagierSmooth

/-!
# Passing from smooth uniqueness to logarithmic representatives

The approximation is only used on the free product law. On the singular
equation law each chosen smoothing already satisfies the pointwise identity.
-/
noncomputable section
open NumberField Finset Filter MeasureTheory WeightFive.FourierCount Metric
open GlobalSieve MainData DirectLabels DirectLabels.Groups DirectBox SliceShift SliceMollify
open scoped Classical Topology ContDiff
namespace FiniteANOVA
set_option maxHeartbeats 6400000
set_option synthInstance.maxHeartbeats 340000
set_option synthInstance.maxSize 580
set_option maxRecDepth 3700

variable {F : Type} [Field F] [NumberField F] {k m N : ℕ}
    {P : Family (Axis F) (Fin m)} {G : Groups (Fin m) (4*N+2)}
    {e : Fin k ↪ Fin m} {h : (fixedSet e).card < 4*N+2}
    {u : FreeBox P e → ∀ i, ↥(P.Z i)} {ν : Measure (FreeBox P e)}
    (sol : Solution P (Midpoint.coeff F) G e h u ν)
    (hu : ∀ z i, u z (e i) = z i) (hf : ∀ j ∈ fixedSet e, ∀ z y, u z j = u y j)
    (hZ : P.Z = fun _ => box F) (hp : ∀ i, ∀ x ∈ interior (P.Z i), 0 < P.ρ i x)
    (hs : ∀ i, P.Z i ⊆ (P.μ i).support)
    (μ : Measure ↥(shifts G (fixedSet e) (Coord F))) [μ.IsAddHaarMeasure]
    {J : Type} [Fintype J] (b : J → (InfinitePlace F → ℂ) → ℝ)
    {C : J → Type} [∀ j, Fintype (C j)] (s : ∀ j, C j → Finset (Fin m))
    (g : ∀ j i, (Active e (s j i) → Coord F) → ℝ)
    (hl : ∀ j i, fixedSet e ⊆ s j i) (hn : ∀ j i, (s j i).card ≤ N)
    (hg : ∀ j i, ∀ K ⊆ coordOpen F (Active e (s j i)), IsCompact K → MemLp (g j i) 2 (volume.restrict K))

include sol hu hf hZ hp hs hl hn hg in
theorem Solution.zero_limit (hc : ∀ j, Continuous (b j))
    (hinj : SmoothSlice P G e u b)
    (hq : ∀ᵐ z ∂ν, (∑ j, b j (G.ratio F (fill P e u z)) *
        ∑ i, g j i (fun l => freeLog z l.val)) = 0)
    (hint : ∀ᵐ z ∂FreeLaw P e, freeLog z ∈ ball 0 1)
    {ε : ℕ → ℝ} (hε : ∀ r, 0 < ε r) (ht : Tendsto ε atTop (𝓝 0))
    (hconv : ∀ j i, ∀ᵐ z ∂FreeLaw P e, Tendsto (fun r =>
       term e (s j i) G μ (ε r) (hε r) (g j i) (fun l => freeLog z l.val)) atTop
       (𝓝 (g j i (fun l => freeLog z l.val)))) :
    ∀ᵐ z ∂FreeLaw P e, ∀ j, (∑ i, g j i (fun l => freeLog z l.val)) = 0 := by
  refine ae_all_iff.mpr fun j => ?_
  filter_upwards [hint,ae_all_iff.mpr (hconv j)] with z hz hv
  have hb : ∀ᶠ r in atTop, freeLog z ∈ ball 0 (1 - ε r) := by
    rw [mem_ball_zero_iff] at hz
    filter_upwards [ht.eventually (gt_mem_nhds (by linarith : 0 < 1 - ‖freeLog z‖))] with r hr
    exact mem_ball_zero_iff.mpr (by change ε r < 1 - ‖freeLog z‖ at hr; linarith)
  have hv' := tendsto_finset_sum Finset.univ (fun i _ => hv i)
  refine tendsto_nhds_unique hv' (tendsto_const_nhds.congr' ?_)
  filter_upwards [hb,ht.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/6))] with r hr hr'
  exact (sol.zero_smooth hu hf hZ hp hs μ b s g hl hn hg hc hinj hq (hε r) hr' z hr j).symm

end FiniteANOVA
#print axioms FiniteANOVA.Solution.zero_limit
