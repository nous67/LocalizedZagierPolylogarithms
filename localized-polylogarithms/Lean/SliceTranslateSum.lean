import SliceTranslateAverage
import SliceMollifySum
import SliceTranslateRatio

/-!
# Pointwise smoothing of every live summand on an actual midpoint slice

The coefficients are unchanged by zero-total shifts and need only be
continuous at the point being tested. Each summand may be merely locally
square integrable in its own active logarithmic coordinates.
-/
noncomputable section
open NumberField Finset Filter MeasureTheory WeightFive.FourierCount Metric
open GlobalSieve MainData DirectLabels DirectLabels.Groups DirectBox SliceShift SliceMollify
open scoped Classical Topology
namespace FiniteANOVA
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 280000
set_option synthInstance.maxSize 520

variable {F : Type} [Field F] [NumberField F] {k m N : ℕ}
    {P : Family (Axis F) (Fin m)} {G : Groups (Fin m) (4*N+2)}
    {e : Fin k ↪ Fin m} {h : (fixedSet e).card < 4*N+2}
    {u : FreeBox P e → ∀ i, ↥(P.Z i)} {ν : Measure (FreeBox P e)}
    (sol : Solution P (Midpoint.coeff F) G e h u ν)
    (hu : ∀ z i, u z (e i) = z i) (hf : ∀ j ∈ fixedSet e, ∀ z y, u z j = u y j)
    (hZ : P.Z = fun _ => box F) (hp : ∀ i, ∀ x ∈ interior (P.Z i), 0 < P.ρ i x)
    (hs : ∀ i, P.Z i ⊆ (P.μ i).support)
    (μ : Measure ↥(shifts G (fixedSet e) (Coord F))) [μ.IsAddHaarMeasure]
    {I : Type} [Fintype I] (s : I → Finset (Fin m))
    (g : ∀ i, (Active e (s i) → Coord F) → ℝ) (a : I → (Fin m → Coord F) → ℝ)
    (hl : ∀ i, fixedSet e ⊆ s i) (hn : ∀ i, (s i).card ≤ N)
    (hg : ∀ i, ∀ K ⊆ coordOpen F (Active e (s i)), IsCompact K → MemLp (g i) 2 (volume.restrict K))
    {ε : ℝ} (hε : 0 < ε)

include sol hu hf hZ hp hs hl hn hg in
theorem Solution.smooth_sum
    (hi : ∀ i x, ∀ t : shifts G (fixedSet e) (Coord F), a i (x - t.val) = a i x)
    (hq : ∀ᵐ z ∂ν, weighted e s g a (fullLog P e u z) = 0)
    {x : FreeBox P e} (hx : freeLog x ∈ ball 0 (1-ε))
    (he : G.fullEquation (Midpoint.coeff F) (fill P e u x) = 0)
    (hc : ∀ i, ContinuousAt (a i) (fullLog P e u x)) :
    averaged e G μ s g a ε hε (fullLog P e u x) = 0 := by
  have H (z : FreeBox P e) : fullLog P e u z ∘ e = freeLog z := funext (fullLog_free hu z)
  let A := averaged e G μ s g a ε hε ∘ fullLog P e u
  have ha : ∀ᵐ z ∂ν, freeLog z ∈ ball 0 (1-ε) → A z = 0 := by
    filter_upwards [sol.shift_kernel hu hf hZ hp μ hε
      (q:=fun y => weighted e s g a y = 0) hq] with z hz
    intro hmem
    have hmem' : fullLog P e u z ∘ e ∈ ball 0 (1-ε) := by rwa [H]
    exact averaged_zero e G μ s g a hl hn hg hε hmem' (fun i => hi i _) (hz hmem)
  have hx' : fullLog P e u x ∘ e ∈ ball 0 (1-ε) := by rwa [H]
  have hc' := averaged_continuousAt e G μ s g a hl hn hg hε hx' hc
  exact sol.local_vanish hu hZ hp hε hs ha hx he
    (hc'.comp (fullLog_continuousAt hu hf hZ x))

include hZ in
theorem fullLog_exp (u : FreeBox P e → ∀ i, ↥(P.Z i)) (z : FreeBox P e) :
    expAll F (fullLog P e u z) = fill P e u z :=
  funext fun j => chart_logs F ((congrFun hZ j) ▸ (u z j).property)

include sol hu hf hZ hp hs hl hn hg in
theorem Solution.smooth_ratio_sum
    (b : I → (InfinitePlace F → ℂ) → ℝ)
    (hq : ∀ᵐ z ∂ν, (∑ i, b i (G.ratio F (fill P e u z)) *
      g i (fun j => freeLog z j.val)) = 0)
    {x : FreeBox P e} (hx : freeLog x ∈ ball 0 (1-ε))
    (he : G.fullEquation (Midpoint.coeff F) (fill P e u x) = 0)
    (hc : ∀ i, ContinuousAt (b i) (G.ratio F (fill P e u x))) :
    (∑ i, b i (G.ratio F (fill P e u x)) *
      term e (s i) G μ ε hε (g i) (fun j => freeLog x j.val)) = 0 := by
  let A := fun i => b i ∘ G.ratio F ∘ expAll F
  have hi (i) (y) (t : shifts G (fixedSet e) (Coord F)) : A i (y - t.val) = A i y := by
    simp only [A,Function.comp_apply,G.ratio_shift (fixedSet e) y t]
  have hq' : ∀ᵐ z ∂ν, weighted e s g A (fullLog P e u z) = 0 := by
    simpa only [weighted,A,Function.comp_apply,fullLog_free hu,fullLog_exp hZ] using hq
  have hc' (i) : ContinuousAt (A i) (fullLog P e u x) := by
    refine ContinuousAt.comp (f:=G.ratio F ∘ expAll F) (g:=b i) ?_
      G.ratio_exp_continuous.continuousAt
    simpa only [Function.comp_apply,fullLog_exp hZ] using hc i
  have H := sol.smooth_sum hu hf hZ hp hs μ s g A hl hn hg hε hi hq' hx he hc'
  simpa only [averaged,A,Function.comp_apply,fullLog_free hu,fullLog_exp hZ] using H

end FiniteANOVA
#print axioms FiniteANOVA.Solution.smooth_ratio_sum
#print axioms FiniteANOVA.Solution.smooth_sum
