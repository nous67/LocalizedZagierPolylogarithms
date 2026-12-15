import SliceMollifyLabels

/-!
# Mean-square approximation on the surviving labels of a live support
-/
noncomputable section
open MeasureTheory Filter Metric Function Finset
open DirectLabels FiniteANOVA SliceShift
open scoped Classical Topology
namespace SliceMollify
set_option maxHeartbeats 3400000
set_option synthInstance.maxHeartbeats 220000
set_option synthInstance.maxSize 350

variable {m k N : ℕ} (e : Fin k ↪ Fin m) (s : Finset (Fin m))
    (G : Groups (Fin m) (4*N+2)) {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E]
    [Measure.IsAddHaarMeasure (volume : Measure E)]
    (μ : Measure ↥(shifts G (fixedSet e) E)) [μ.IsAddHaarMeasure]

theorem term_square (hs : fixedSet e ⊆ s) (hn : s.card ≤ N)
    (g : (Active e s → E) → ℝ) (hm : Measurable g)
    (hg : ∀ K ⊆ ball (0 : Active e s → E) 1, IsCompact K → MemLp g 2 (volume.restrict K))
    {ι : Type} {l : Filter ι} [l.IsCountablyGenerated]
    {ε : ι → ℝ} (hε : ∀ i, 0 < ε i) (ht : Tendsto ε l (𝓝 0))
    {r : ℝ} (hr : r < 1) :
    Tendsto (fun i => ∫ y in closedBall (0 : Active e s → E) r,
      (term e s G μ (ε i) (hε i) g y - g y)^2) l (𝓝 0) := by
  obtain ⟨L,hL⟩ := active_split e s G (E := E) hs hn
  unfold term
  exact local_square_limit (activeProject e s G (E := E)) L hL (active_bound e s G (E := E))
    μ volume hε ht hm hg hr

end SliceMollify
#print axioms SliceMollify.term_square
