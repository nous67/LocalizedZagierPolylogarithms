import GoncharovShift
import SliceMollifyBox

/-!
# Averaging on the scaled logarithmic box

A shift in the support of the common kernel stays in the original open
cube for each point of the smaller cube. Hence an equation holding
almost everywhere also holds after averaging over the shifts
in the scaled logarithmic coordinates.
-/
noncomputable section
open NumberField Finset Filter MeasureTheory WeightFive.FourierCount Metric
open GlobalSieve MainData DirectLabels DirectLabels.Groups SliceTranslate
open DirectBox (Coord Vec coordOpen)
open SliceMollify
open scoped Classical Topology
open FiniteANOVA
namespace GoncharovBox
set_option maxHeartbeats 3500000
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 480

variable {F : Type} [Field F] [NumberField F] {k m N : ℕ}
    {P : Family (Axis F) (Fin m)} {G : Groups (Fin m) (4*N+2)} {d : Coeff F}
    {e : Fin k ↪ Fin m} {h : (fixedSet e).card < 4*N+2}
    {u : FreeBox P e → ∀ i, ↥(P.Z i)} {ν : Measure (FreeBox P e)}
    (sol : Solution P d G e h u ν)
    (hu : ∀ z i, u z (e i) = z i) (hf : ∀ j ∈ fixedSet e, ∀ z y, u z j = u y j)
    {R : ℝ} {hr : 0 < R}
    (hZ : P.Z = fun _ => box F R hr) (hp : ∀ i, ∀ x ∈ interior (P.Z i), 0 < P.ρ i x)
    (μ : Measure ↥(SliceShift.shifts G (fixedSet e) (Coord F))) [μ.IsAddHaarMeasure]
    {ε : ℝ} (hε : 0 < ε)

include hε in
theorem stays_inside {z : FreeBox P e} (hz : freeLog R hr z ∈ ball 0 (1-ε))
    {t : SliceShift.shifts G (fixedSet e) (Coord F)} (ht : t ∈ ball 0 (ε/2)) :
    freeLog R hr z - t.val ∘ e ∈ coordOpen F (Fin k) := by
  refine Set.mem_univ_pi.mpr fun i => mem_ball_zero_iff.mpr ?_
  have h₁ := (norm_le_pi_norm (freeLog R hr z) i).trans_lt (mem_ball_zero_iff.mp hz)
  have h₂ := (norm_le_pi_norm t.val (e i)).trans_lt (mem_ball_zero_iff.mp ht)
  exact (norm_sub_le (freeLog R hr z i) (t.val (e i))).trans_lt (by linarith)

include sol hu hf hZ hp hε in
theorem _root_.FiniteANOVA.Solution.scaled_shift_small {q : (Fin m → Coord F) → Prop}
    (hq : ∀ᵐ z ∂ν, q (fullLog R hr P e u z)) :
    ∀ᵐ z ∂ν, freeLog R hr z ∈ ball 0 (1-ε) →
      ∀ᵐ t ∂μ, ‖t‖ < ε/2 → q (fullLog R hr P e u z - t.val) := by
  filter_upwards [sol.scaled_shift_fubini_full hu hf hZ hp μ hq] with z hz
  intro hmem
  filter_upwards [hz] with t ht
  exact fun hn => ht (stays_inside hε hmem (t:=t) (mem_ball_zero_iff.mpr hn))

include sol hu hf hZ hp in
theorem _root_.FiniteANOVA.Solution.scaled_shift_kernel {q : (Fin m → Coord F) → Prop}
    (hq : ∀ᵐ z ∂ν, q (fullLog R hr P e u z)) :
    ∀ᵐ z ∂ν, freeLog R hr z ∈ ball 0 (1-ε) →
      ∀ᵐ t ∂μ, (kernel ε hε).normed μ t ≠ 0 → q (fullLog R hr P e u z - t.val) := by
  filter_upwards [sol.scaled_shift_fubini_full hu hf hZ hp μ hq] with z hz
  intro hmem
  filter_upwards [hz] with t ht
  intro hn
  let φ : ContDiffBump (0 : ↥(SliceShift.shifts G (fixedSet e) (Coord F))) := kernel ε hε
  have hm : t ∈ ball 0 φ.rOut := by
    rw [← φ.support_normed_eq (μ := μ)]
    exact hn
  exact ht (stays_inside hε hmem hm)

include sol hu hf hZ hp in
theorem _root_.FiniteANOVA.Solution.scaled_shift_average {g : (Fin m → Coord F) → ℝ}
    (hg : ∀ᵐ z ∂ν, g (fullLog R hr P e u z) = 0) :
    ∀ᵐ z ∂ν, freeLog R hr z ∈ ball 0 (1-ε) →
      (∫ t, (kernel ε hε).normed μ t * g (fullLog R hr P e u z - t.val) ∂μ) = 0 := by
  filter_upwards [sol.scaled_shift_kernel hu hf hZ hp μ hε (q:=fun x => g x = 0) hg] with z hz
  intro hmem
  apply integral_eq_zero_of_ae
  filter_upwards [hz hmem] with t ht
  exact mul_eq_zero.mpr (or_iff_not_imp_left.mpr ht)

end GoncharovBox
#print axioms FiniteANOVA.Solution.scaled_shift_small
#print axioms FiniteANOVA.Solution.scaled_shift_kernel
#print axioms FiniteANOVA.Solution.scaled_shift_average
