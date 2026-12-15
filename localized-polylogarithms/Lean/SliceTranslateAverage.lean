import SliceTranslateFubini
import SliceMollifyBox
import FiniteANOVAInterior

/-!
# From an almost-everywhere equation to a pointwise smoothed equation

A shift in the support of the common kernel stays in the original open
cube for each point of the smaller cube. Hence an equation holding
almost everywhere also holds after averaging over the shifts, and at
each interior solution where this average is continuous.
-/
noncomputable section
open NumberField Finset Filter MeasureTheory WeightFive.FourierCount Metric
open GlobalSieve MainData DirectLabels DirectLabels.Groups DirectBox SliceTranslate
open SliceMollify
open scoped Classical Topology
namespace FiniteANOVA
set_option maxHeartbeats 3500000
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 480

variable {F : Type} [Field F] [NumberField F] {k m N : ℕ}
    {P : Family (Axis F) (Fin m)} {G : Groups (Fin m) (4*N+2)} {d : Coeff F}
    {e : Fin k ↪ Fin m} {h : (fixedSet e).card < 4*N+2}
    {u : FreeBox P e → ∀ i, ↥(P.Z i)} {ν : Measure (FreeBox P e)}
    (sol : Solution P d G e h u ν)
    (hu : ∀ z i, u z (e i) = z i) (hf : ∀ j ∈ fixedSet e, ∀ z y, u z j = u y j)
    (hZ : P.Z = fun _ => box F) (hp : ∀ i, ∀ x ∈ interior (P.Z i), 0 < P.ρ i x)
    (μ : Measure ↥(SliceShift.shifts G (fixedSet e) (Coord F))) [μ.IsAddHaarMeasure]
    {ε : ℝ} (hε : 0 < ε)

include hu in
theorem fullLog_free (z : FreeBox P e) (i : Fin k) :
    fullLog P e u z (e i) = freeLog z i := by
  simp only [fullLog,logAll,fill,hu,freeLog,freeVal]

include hu hf hZ in
theorem fullLog_continuousAt (z : FreeBox P e) : ContinuousAt (fullLog P e u) z := by
  have H := (fill_closed P e u hu hf z).continuous
  apply Continuous.continuousAt
  apply continuous_pi
  intro i
  have hmem (y : FreeBox P e) : (fill P e u y) i ∈ box F :=
    (congrFun hZ i) ▸ (u y i).property
  exact (logs_continuous F).comp_continuous ((continuous_apply i).comp H) hmem

include hε in
theorem stays_inside {z : FreeBox P e} (hz : freeLog z ∈ ball 0 (1-ε))
    {t : SliceShift.shifts G (fixedSet e) (Coord F)} (ht : t ∈ ball 0 (ε/2)) :
    freeLog z - t.val ∘ e ∈ coordOpen F (Fin k) := by
  refine Set.mem_univ_pi.mpr fun i => mem_ball_zero_iff.mpr ?_
  have h₁ := (norm_le_pi_norm (freeLog z) i).trans_lt (mem_ball_zero_iff.mp hz)
  have h₂ := (norm_le_pi_norm t.val (e i)).trans_lt (mem_ball_zero_iff.mp ht)
  exact (norm_sub_le (freeLog z i) (t.val (e i))).trans_lt (by linarith)

include sol hu hf hZ hp hε in
theorem Solution.shift_small {q : (Fin m → Coord F) → Prop}
    (hq : ∀ᵐ z ∂ν, q (fullLog P e u z)) :
    ∀ᵐ z ∂ν, freeLog z ∈ ball 0 (1-ε) →
      ∀ᵐ t ∂μ, ‖t‖ < ε/2 → q (fullLog P e u z - t.val) := by
  filter_upwards [sol.shift_fubini_full hu hf hZ hp μ hq] with z hz
  intro hmem
  filter_upwards [hz] with t ht
  exact fun hn => ht (stays_inside hε hmem (t:=t) (mem_ball_zero_iff.mpr hn))

include sol hu hf hZ hp in
theorem Solution.shift_kernel {q : (Fin m → Coord F) → Prop}
    (hq : ∀ᵐ z ∂ν, q (fullLog P e u z)) :
    ∀ᵐ z ∂ν, freeLog z ∈ ball 0 (1-ε) →
      ∀ᵐ t ∂μ, (kernel ε hε).normed μ t ≠ 0 → q (fullLog P e u z - t.val) := by
  filter_upwards [sol.shift_fubini_full hu hf hZ hp μ hq] with z hz
  intro hmem
  filter_upwards [hz] with t ht
  intro hn
  let φ : ContDiffBump (0 : ↥(SliceShift.shifts G (fixedSet e) (Coord F))) := kernel ε hε
  have hm : t ∈ ball 0 φ.rOut := by
    rw [← φ.support_normed_eq (μ := μ)]
    exact hn
  exact ht (stays_inside hε hmem hm)

include sol hu hf hZ hp in
theorem Solution.shift_average {g : (Fin m → Coord F) → ℝ}
    (hg : ∀ᵐ z ∂ν, g (fullLog P e u z) = 0) :
    ∀ᵐ z ∂ν, freeLog z ∈ ball 0 (1-ε) →
      (∫ t, (kernel ε hε).normed μ t * g (fullLog P e u z - t.val) ∂μ) = 0 := by
  filter_upwards [sol.shift_kernel hu hf hZ hp μ hε (q:=fun x => g x = 0) hg] with z hz
  intro hmem
  apply integral_eq_zero_of_ae
  filter_upwards [hz hmem] with t ht
  exact mul_eq_zero.mpr (or_iff_not_imp_left.mpr ht)

include hZ hε in
theorem inner_coordinates {x : FreeBox P e} (hx : freeLog x ∈ ball 0 (1-ε)) :
    ∀ i, (x i).val ∈ interior (P.Z (e i)) := by
  intro i
  have hi := (norm_le_pi_norm (freeLog x) i).trans_lt (mem_ball_zero_iff.mp hx)
  have he : (x i).val ∈ box F := (congrFun hZ (e i)) ▸ (x i).property
  have hmem : interior (box F) ⊆ interior (P.Z (e i)) := by rw [hZ]
  apply hmem
  exact DirectBox.inner F ⟨freeLog x i,mem_ball_zero_iff.mpr (by linarith),chart_logs F he⟩

variable (mid : Solution P (Midpoint.coeff F) G e h u ν)
    (hs : ∀ i, P.Z i ⊆ (P.μ i).support)

include mid hu hZ hs hp hε in
theorem Solution.local_vanish {A : FreeBox P e → ℝ}
    (ha : ∀ᵐ z ∂ν, freeLog z ∈ ball 0 (1-ε) → A z = 0)
    {x : FreeBox P e} (hx : freeLog x ∈ ball 0 (1-ε))
    (he : G.fullEquation (Midpoint.coeff F) (fill P e u x) = 0)
    (hc : ContinuousAt A x) : A x = 0 := by
  have hP : ∀ j, ∀ y ∈ P.Z j, ∀ v, mixedEmbedding.normAtPlace v (TileApprox.chart F y) ≠ 0 := by
    rw [hZ]
    exact fun _ => DirectBox.unit F
  have H := mid.interior_support hP hs hp hu (inner_coordinates hZ hε hx) he
  by_contra hn
  have hn' : {z | A z ≠ 0} ∈ 𝓝 x := hc.eventually_ne hn
  have hm : {z : FreeBox P e | freeLog z ∈ ball 0 (1-ε)} ∈ 𝓝 x :=
    (freeLog_cont (e:=e) hZ).continuousAt (isOpen_ball.mem_nhds hx)
  have hpos := (Measure.mem_support_iff_forall x).mp H _ (inter_mem hm hn')
  apply hpos.ne'
  refine measure_mono_null ?_ (ae_iff.mp ha)
  exact fun z hz h => hz.2 (h hz.1)

include mid hu hf hZ hs hp in
theorem Solution.smooth_equation {g : (Fin m → Coord F) → ℝ}
    (hg : ∀ᵐ z ∂ν, g (fullLog P e u z) = 0)
    {x : FreeBox P e} (hx : freeLog x ∈ ball 0 (1-ε))
    (he : G.fullEquation (Midpoint.coeff F) (fill P e u x) = 0)
    (hc : ContinuousAt (fun z : FreeBox P e =>
      ∫ t, (kernel ε hε).normed μ t * g (fullLog P e u z - t.val) ∂μ) x) :
    (∫ t, (kernel ε hε).normed μ t * g (fullLog P e u x - t.val) ∂μ) = 0 :=
  mid.local_vanish hu hZ hp hε hs (mid.shift_average hu hf hZ hp μ hε hg) hx he hc

end FiniteANOVA
#print axioms FiniteANOVA.Solution.shift_small
#print axioms FiniteANOVA.Solution.shift_average
#print axioms FiniteANOVA.Solution.local_vanish
#print axioms FiniteANOVA.Solution.smooth_equation
