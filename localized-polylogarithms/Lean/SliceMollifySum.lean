import SliceMollifyLabels

/-!
# Weighted sums averaged over common zero-total shifts
-/
noncomputable section
open MeasureTheory Filter Metric Function NumberField Finset
open DirectBox DirectLabels FiniteANOVA SliceShift
open scoped Classical Topology Convolution ContDiff
namespace SliceMollify
set_option maxHeartbeats 2700000
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 340

variable {m k N : ℕ} (e : Fin k ↪ Fin m) (G : Groups (Fin m) (4*N+2))
    {F : Type} [Field F] [NumberField F]
    (μ : Measure ↥(shifts G (fixedSet e) (Coord F))) [μ.IsAddHaarMeasure]
    {I : Type} [Fintype I] (s : I → Finset (Fin m))
    (g : ∀ i, (Active e (s i) → Coord F) → ℝ) (a : I → (Fin m → Coord F) → ℝ)
    (hs : ∀ i, fixedSet e ⊆ s i) (hn : ∀ i, (s i).card ≤ N)
    (hg : ∀ i, ∀ K ⊆ coordOpen F (Active e (s i)), IsCompact K → MemLp (g i) 2 (volume.restrict K))
    {ε : ℝ} (hε : 0 < ε) {x : Fin m → Coord F} (hx : x ∘ e ∈ ball 0 (1-ε))

def weighted (x : Fin m → Coord F) := ∑ i, a i x * g i (fun j => x (e j))

def averaged (ε : ℝ) (hε : 0 < ε) (x : Fin m → Coord F) :=
  ∑ i, a i x * term e (s i) G μ ε hε (g i) (fun j => x (e j))

include hx in
theorem active_mem (t : Finset (Fin m)) :
    (fun j : Active e t => x (e j)) ∈ ball 0 (1-ε) := by
  apply mem_ball_zero_iff.mpr
  have hu := mem_ball_zero_iff.mp hx
  exact lt_of_le_of_lt ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
    (fun i => norm_le_pi_norm (x ∘ e) i.val)) hu

include hs hn hg hx in
theorem averaged_continuousAt
    (ha : ∀ i, ContinuousAt (a i) x) : ContinuousAt (averaged e G μ s g a ε hε) x := by
  unfold averaged
  unfold ContinuousAt
  refine tendsto_finset_sum _ (fun i _ => (ha i).tendsto.mul ?_)
  have hc := (smooth_term e (s i) G μ (g := g i) (hs i) (hn i) hε (by rw [← coord_ball F (Active e (s i))]; exact hg i)).1.continuousOn
  exact (hc.continuousAt (isOpen_ball.mem_nhds (active_mem e hx (s i)))).comp
    (continuous_pi fun j : Active e (s i) => continuous_apply (e j.val)).continuousAt

include hs hn hg hx in
theorem averaged_zero
    (ha : ∀ i, ∀ t : shifts G (fixedSet e) (Coord F), a i (x - t.val) = a i x)
    (hq : ∀ᵐ t ∂μ, (kernel ε hε).normed μ t ≠ 0 → weighted e s g a (x - t.val) = 0) :
    averaged e G μ s g a ε hε x = 0 := by
  let f := fun i (t : shifts G (fixedSet e) (Coord F)) =>
    a i x * ((kernel ε hε).normed μ t * g i (fun j => x (e j) - t.val (e j)))
  have hi : ∀ i ∈ univ, Integrable (f i) μ := fun i _ =>
    ((smooth_term e (s i) G μ (g := g i) (hs i) (hn i) hε (by rw [← coord_ball F (Active e (s i))]; exact hg i)).2 _
      (active_mem e hx (s i))).const_mul (a i x)
  have he : averaged e G μ s g a ε hε x = ∑ i, ∫ t, f i t ∂μ := by
    simp only [averaged,term,average,f,integral_const_mul]
    rfl
  rw [he,← integral_finset_sum _ hi]
  apply integral_eq_zero_of_ae
  filter_upwards [hq] with t ht
  by_cases hw : (kernel ε hε).normed μ t = 0
  · simp [f,hw]
  · have hh := congrArg (fun z => (kernel ε hε).normed μ t * z) (ht hw)
    simp only [weighted,Finset.mul_sum,ha,Pi.sub_apply,mul_zero] at hh
    exact (sum_congr rfl fun i _ => mul_left_comm (a i x) ((kernel ε hε).normed μ t) _).trans hh

end SliceMollify
#print axioms SliceMollify.averaged_continuousAt
#print axioms SliceMollify.averaged_zero
