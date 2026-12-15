import GoncharovTranslateInterior
import GoncharovTranslateRatio
import GoncharovShiftAverage
import SliceMollifySum

/-!
# Pointwise smoothing on scaled coefficient slices

Subtraction of a zero-total shift fixes each coefficient-dependent
argument. The almost-everywhere identity therefore gives a continuous
smoothed identity, which holds at every contracted interior solution.
-/
noncomputable section
open NumberField Finset Filter MeasureTheory WeightFive.FourierCount Metric
open GlobalSieve MainData DirectLabels DirectLabels.Groups SliceShift SliceMollify
open DirectBox (Coord coordOpen)
open FiniteANOVA
open scoped Classical Topology
namespace GoncharovBox
set_option maxHeartbeats 4600000
set_option synthInstance.maxHeartbeats 310000
set_option synthInstance.maxSize 560
set_option maxRecDepth 4200

variable {F : Type} [Field F] [NumberField F] {k m N : ℕ}
    {P : Family (Axis F) (Fin m)} {G : Groups (Fin m) (4*N+2)} {d : Coeff F}
    {R : ℝ} {hr : 0 < R}
    {e : Fin k ↪ Fin m} {h : (fixedSet e).card < 4*N+2}
    {u : FreeBox P e → ∀ i, ↥(P.Z i)} {ν : Measure (FreeBox P e)}
    (sol : Solution P d G e h u ν)
    (hu : ∀ z i, u z (e i) = z i) (hf : ∀ j ∈ fixedSet e, ∀ z y, u z j = u y j)
    (hZ : P.Z = fun _ => box F R hr) (hp : ∀ i, ∀ x ∈ interior (P.Z i), 0 < P.ρ i x)
    (hs : ∀ i, P.Z i ⊆ (P.μ i).support)
    (μ : Measure ↥(shifts G (fixedSet e) (Coord F))) [μ.IsAddHaarMeasure]
    {I : Type} [Fintype I] (s : I → Finset (Fin m))
    (g : ∀ i, (Active e (s i) → Coord F) → ℝ) (a : I → (Fin m → Coord F) → ℝ)
    (hl : ∀ i, fixedSet e ⊆ s i) (hn : ∀ i, (s i).card ≤ N)
    (hg : ∀ i, ∀ K ⊆ coordOpen F (Active e (s i)), IsCompact K → MemLp (g i) 2 (volume.restrict K))
    {ε : ℝ} (hε : 0 < ε)

include hZ hε in
theorem inner_coordinates {x : FreeBox P e} (hx : freeLog R hr x ∈ ball 0 (1-ε)) :
    ∀ i, (x i).val ∈ interior (P.Z (e i)) := by
  intro i
  have hi := (norm_le_pi_norm (freeLog R hr x) i).trans_lt (mem_ball_zero_iff.mp hx)
  have he : (x i).val ∈ box F R hr := (congrFun hZ (e i)) ▸ (x i).property
  have hmem : interior (box F R hr) ⊆ interior (P.Z (e i)) := by rw [hZ]
  exact hmem (inner F R hr ⟨freeLog R hr x i,mem_ball_zero_iff.mpr (by linarith),
    chart_logs F R hr he⟩)

include sol hu hZ hs hp hε in
theorem local_vanish {A : FreeBox P e → ℝ}
    (ha : ∀ᵐ z ∂ν, freeLog R hr z ∈ ball 0 (1-ε) → A z = 0)
    {x : FreeBox P e} (hx : freeLog R hr x ∈ ball 0 (1-ε))
    (he : G.fullEquation d (fill P e u x) = 0)
    (hc : ContinuousAt A x) : A x = 0 := by
  have hP : ∀ j, ∀ y ∈ P.Z j, ∀ v, mixedEmbedding.normAtPlace v (TileApprox.chart F y) ≠ 0 := by
    rw [hZ]
    exact fun _ => unit F R hr
  have H := sol.coeff_interior_support hP hs hp hu (inner_coordinates hZ hε hx) he
  by_contra hn'
  have hm' : {z | A z ≠ 0} ∈ 𝓝 x := hc.eventually_ne hn'
  have hm : {z : FreeBox P e | freeLog R hr z ∈ ball 0 (1-ε)} ∈ 𝓝 x :=
    (freeLog_cont (e:=e) hZ).continuousAt (isOpen_ball.mem_nhds hx)
  have hpos := (Measure.mem_support_iff_forall x).mp H _ (inter_mem hm hm')
  apply hpos.ne'
  refine measure_mono_null ?_ (ae_iff.mp ha)
  exact fun z hz h => hz.2 (h hz.1)

include sol hu hf hZ hp hs hl hn hg in
theorem smooth_sum
    (hi : ∀ i x, ∀ t : shifts G (fixedSet e) (Coord F), a i (x - t.val) = a i x)
    (hq : ∀ᵐ z ∂ν, weighted e s g a (fullLog R hr P e u z) = 0)
    {x : FreeBox P e} (hx : freeLog R hr x ∈ ball 0 (1-ε))
    (he : G.fullEquation d (fill P e u x) = 0)
    (hc : ∀ i, ContinuousAt (a i) (fullLog R hr P e u x)) :
    averaged e G μ s g a ε hε (fullLog R hr P e u x) = 0 := by
  have H (z : FreeBox P e) : fullLog R hr P e u z ∘ e = freeLog R hr z :=
    funext (fullLog_free R hr hu z)
  let A := averaged e G μ s g a ε hε ∘ fullLog R hr P e u
  have ha : ∀ᵐ z ∂ν, freeLog R hr z ∈ ball 0 (1-ε) → A z = 0 := by
    filter_upwards [sol.scaled_shift_kernel hu hf hZ hp μ hε
      (q:=fun y => weighted e s g a y = 0) hq] with z hz
    intro hmem
    have hmem' : fullLog R hr P e u z ∘ e ∈ ball 0 (1-ε) := by rwa [H]
    exact averaged_zero e G μ s g a hl hn hg hε hmem' (fun i => hi i _) (hz hmem)
  have hx' : fullLog R hr P e u x ∘ e ∈ ball 0 (1-ε) := by rwa [H]
  have hc' := averaged_continuousAt e G μ s g a hl hn hg hε hx' hc
  exact local_vanish sol hu hZ hp hs hε ha hx he
    (hc'.comp (fullLog_continuousAt hu hf hZ x))

include sol hu hf hZ hp hs hl hn hg in
theorem smooth_ratio_sum
    (b : I → (InfinitePlace F → ℂ) → ℝ)
    (hq : ∀ᵐ z ∂ν, (∑ i, b i (G.coeffRatio d (fill P e u z)) *
      g i (fun j => freeLog R hr z j.val)) = 0)
    {x : FreeBox P e} (hx : freeLog R hr x ∈ ball 0 (1-ε))
    (he : G.fullEquation d (fill P e u x) = 0)
    (hc : ∀ i, ContinuousAt (b i) (G.coeffRatio d (fill P e u x))) :
    (∑ i, b i (G.coeffRatio d (fill P e u x)) *
      term e (s i) G μ ε hε (g i) (fun j => freeLog R hr x j.val)) = 0 := by
  let A := fun i => b i ∘ G.coeffRatio d ∘ expAll F R hr
  have hi (i) (y) (t : shifts G (fixedSet e) (Coord F)) : A i (y - t.val) = A i y := by
    simp only [A,Function.comp_apply,coeffRatio_shift R hr G d (fixedSet e) y t]
  have hq' : ∀ᵐ z ∂ν, weighted e s g A (fullLog R hr P e u z) = 0 := by
    simpa only [weighted,A,Function.comp_apply,fullLog_free R hr hu,fullLog_exp hZ] using hq
  have hc' (i) : ContinuousAt (A i) (fullLog R hr P e u x) := by
    refine ContinuousAt.comp (f:=G.coeffRatio d ∘ expAll F R hr) (g:=b i) ?_
      (coeffRatio_exp_continuous R hr G d).continuousAt
    simpa only [Function.comp_apply,fullLog_exp hZ] using hc i
  have H := smooth_sum sol hu hf hZ hp hs μ s g A hl hn hg hε hi hq' hx he hc'
  simpa only [averaged,A,Function.comp_apply,fullLog_free R hr hu,fullLog_exp hZ] using H

end GoncharovBox
#print axioms GoncharovBox.local_vanish
#print axioms GoncharovBox.smooth_sum
#print axioms GoncharovBox.smooth_ratio_sum

