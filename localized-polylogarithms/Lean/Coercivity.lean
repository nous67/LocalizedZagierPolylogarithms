import Mathlib

/-!
# A compactness criterion for restriction estimates

The finite-rank projection can be fixed once the total cell error is small.
A minimizing sequence has a subsequence with convergent projected images.
An estimate on pairwise differences then gives strong convergence.
-/
open Filter Topology Finset
noncomputable section
namespace Coercivity

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The projection onto cell constants in the first n coordinates. -/
def chain (U : ℕ → Submodule ℝ E) [∀ i, (U i).HasOrthogonalProjection] : ℕ → E →L[ℝ] E
  | 0 => ContinuousLinearMap.id ℝ E
  | n+1 => (U n).starProjection.comp (chain U n)

section
variable (U : ℕ → Submodule ℝ E) [∀ i, (U i).HasOrthogonalProjection]

theorem contract (n : ℕ) (x : E) : ‖chain U n x‖ ≤ ‖x‖ := by
  induction n with
  | zero => exact le_rfl
  | succ n ih => exact ((U n).norm_starProjection_apply_le _).trans ih

variable (comm : ∀ i j x, (U i).starProjection ((U j).starProjection x) =
    (U j).starProjection ((U i).starProjection x))
include comm

theorem commute (n i : ℕ) (x : E) :
    chain U n ((U i).starProjection x) = (U i).starProjection (chain U n x) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (U n).starProjection (chain U n _) =
        (U i).starProjection ((U n).starProjection _)
    rw [ih, comm]
    rfl

/-- Loss of squared norm is bounded by the sum of the individual losses. -/
theorem telescope (n : ℕ) (x : E) :
    ‖x‖ ^ 2 ≤ ‖chain U n x‖ ^ 2 +
    ∑ i ∈ range n, ‖x - (U i).starProjection x‖ ^ 2 := by
  induction n with
  | zero => simp [chain]
  | succ n ih =>
    rw [sum_range_succ]
    have hp := Submodule.norm_sq_eq_add_norm_sq_starProjection (chain U n x) (U n)
    rw [Submodule.starProjection_orthogonal_val] at hp
    have hc := contract U n (x - (U n).starProjection x)
    rw [map_sub, commute U comm n n x] at hc
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hc 2
    rw [chain, ContinuousLinearMap.comp_apply]
    linarith

theorem global_bound (n : ℕ) (T : E →L[ℝ] F) {A δ : ℝ}
    (hδ : n * δ ≤ 1/2)
    (tail : ∀ i < n, ∀ x : E, ‖x - (U i).starProjection x‖ ^ 2 ≤
      A * ‖T x‖ ^ 2 + δ * ‖x‖ ^ 2) (x : E) :
    ‖x‖ ^ 2 ≤ 2 * ‖chain U n x‖ ^ 2 + (2 * n * A) * ‖T x‖ ^ 2 := by
  have hsum := sum_le_sum (s := range n) (fun i hi => tail i (mem_range.mp hi) x)
  rw [sum_const, card_range, nsmul_eq_mul] at hsum
  have ht := telescope U comm n x
  have hδ' := mul_le_mul_of_nonneg_right hδ (sq_nonneg ‖x‖)
  linarith
end

/-- Pull the Cauchy property back from a pair of bounded linear maps. -/
theorem cauchy_of_images (P : E →L[ℝ] E) (T : E →L[ℝ] F) {B : ℝ}
    (hB : 0 ≤ B) (h : ∀ x, ‖x‖ ^ 2 ≤ 2 * ‖P x‖ ^ 2 + B * ‖T x‖ ^ 2)
    (u : ℕ → E) (hp : CauchySeq fun m => P (u m))
    (ht : CauchySeq fun m => T (u m)) : CauchySeq u := by
  obtain ⟨b,hb,hpb,hlim⟩ := cauchySeq_iff_le_tendsto_0.mp hp
  obtain ⟨c,hc,htc,clim⟩ := cauchySeq_iff_le_tendsto_0.mp ht
  refine cauchySeq_iff_le_tendsto_0.mpr
    ⟨fun m => Real.sqrt (2 * b m ^ 2 + B * c m ^ 2), fun _ => Real.sqrt_nonneg _, ?_, ?_⟩
  · intro i j N hi hj
    apply Real.le_sqrt_of_sq_le
    have x := h (u i - u j)
    rw [map_sub, map_sub, ← dist_eq_norm, ← dist_eq_norm, ← dist_eq_norm] at x
    refine x.trans (add_le_add ?_ ?_)
    · exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ dist_nonneg (hpb i j N hi hj) 2) (by norm_num)
    · exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ dist_nonneg (htc i j N hi hj) 2) hB
  · simpa using (((hlim.pow 2).const_mul 2).add ((clim.pow 2).const_mul B)).sqrt

variable [CompleteSpace E]

theorem no_minimizer (P : E →L[ℝ] E) (T : E →L[ℝ] F) {B : ℝ}
    (hB : 0 ≤ B) (h : ∀ x, ‖x‖ ^ 2 ≤ 2 * ‖P x‖ ^ 2 + B * ‖T x‖ ^ 2)
    (hrank : FiniteDimensional ℝ (LinearMap.range P.toLinearMap))
    (hinj : Function.Injective T) (u : ℕ → E) (hu : ∀ m, ‖u m‖ = 1)
    (ht : Tendsto (fun m => T (u m)) atTop (𝓝 0)) : False := by
  let V := LinearMap.range P.toLinearMap
  letI : FiniteDimensional ℝ V := hrank
  letI : ProperSpace V := FiniteDimensional.proper_real V
  let v : ℕ → V := fun m => P.rangeRestrict (u m)
  have hv (m : ℕ) : v m ∈ Metric.closedBall (0 : V) ‖P‖ := by
    rw [Metric.mem_closedBall, dist_zero_right]
    change ‖P (u m)‖ ≤ ‖P‖
    simpa [hu] using P.le_opNorm (u m)
  obtain ⟨z,_,φ,hφ,hz⟩ := (isCompact_closedBall (0 : V) ‖P‖).tendsto_subseq hv
  have hP : Tendsto (fun m => P (u (φ m))) atTop (𝓝 (z : E)) :=
    (continuous_subtype_val.tendsto z).comp hz
  have hT : Tendsto (fun m => T (u (φ m))) atTop (𝓝 0) := ht.comp hφ.tendsto_atTop
  have hy := cauchy_of_images P T hB h (u ∘ φ) hP.cauchySeq hT.cauchySeq
  obtain ⟨x,hx⟩ := cauchySeq_tendsto_of_complete hy
  have h0 : T x = 0 := tendsto_nhds_unique ((T.continuous.tendsto x).comp hx) hT
  have hx0 : x = 0 := hinj (h0.trans (map_zero T).symm)
  have h1 : ‖x‖ = 1 := tendsto_nhds_unique hx.norm (by simp [hu])
  simp [hx0] at h1

/-- Fixed cells suffice. A small additive error proportional to the norm square
is absorbed before passing to the compactness argument. -/
theorem coercive (U : ℕ → Submodule ℝ E) [∀ i, (U i).HasOrthogonalProjection]
    (comm : ∀ i j x, (U i).starProjection ((U j).starProjection x) =
      (U j).starProjection ((U i).starProjection x))
    (n : ℕ) (T : E →L[ℝ] F) (hinj : Function.Injective T)
    (hrank : FiniteDimensional ℝ (LinearMap.range (chain U n).toLinearMap))
    {A δ : ℝ} (hA : 0 ≤ A) (hδ : n * δ ≤ 1/2)
    (tail : ∀ i < n, ∀ x : E, ‖x - (U i).starProjection x‖ ^ 2 ≤
      A * ‖T x‖ ^ 2 + δ * ‖x‖ ^ 2) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ x, γ * ‖x‖ ^ 2 ≤ ‖T x‖ ^ 2 := by
  have hunit : ∃ c : ℝ, 0 < c ∧ ∀ x : E, ‖x‖ = 1 → c ≤ ‖T x‖ := by
    by_contra! hbad
    choose u hu hv using fun m : ℕ => hbad (1 / (m+1 : ℝ)) (by positivity)
    have ht : Tendsto (fun m => T (u m)) atTop (𝓝 0) := by
      apply tendsto_zero_iff_norm_tendsto_zero.mpr
      exact squeeze_zero (fun _ => norm_nonneg _) (fun m => (hv m).le)
        tendsto_one_div_add_atTop_nhds_zero_nat
    exact no_minimizer (chain U n) T (B := 2 * n * A) (by positivity)
      (global_bound U comm n T hδ tail) hrank hinj u hu ht
  obtain ⟨c,hc,hunit⟩ := hunit
  refine ⟨c^2, by positivity, ?_⟩
  intro x
  by_cases hx : x = 0
  · simp [hx]
  have hu := hunit ((‖x‖⁻¹ : ℝ) • x) (by simpa using norm_smul_inv_norm (𝕜 := ℝ) hx)
  rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity),
      ← div_eq_inv_mul] at hu
  rw [← mul_pow]
  exact pow_le_pow_left₀ (by positivity) ((le_div_iff₀ (norm_pos_iff.mpr hx)).mp hu) 2

/-- The induction form used in the manuscript. For each coordinate the
high-frequency part has a lower bound γ₀ by freezing that coordinate.
The pairing with the cell-constant part is small by marginal continuity. -/
theorem from_cross {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G]
    (U : ℕ → Submodule ℝ E) [∀ i, (U i).HasOrthogonalProjection]
    (comm : ∀ i j x, (U i).starProjection ((U j).starProjection x) =
      (U j).starProjection ((U i).starProjection x))
    (n : ℕ) (T : E →L[ℝ] G) (hinj : Function.Injective T)
    (hrank : FiniteDimensional ℝ (LinearMap.range (chain U n).toLinearMap))
    {γ₀ ε : ℝ} (hγ : 0 < γ₀) (hε : 4 * n * ε ≤ γ₀)
    (high : ∀ i < n, ∀ x : E, γ₀ * ‖x - (U i).starProjection x‖ ^ 2 ≤
      ‖T (x - (U i).starProjection x)‖ ^ 2)
    (cross : ∀ i < n, ∀ x : E,
      |inner ℝ (T (x - (U i).starProjection x)) (T ((U i).starProjection x))| ≤
        ε * ‖x‖ ^ 2) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ x, γ * ‖x‖ ^ 2 ≤ ‖T x‖ ^ 2 := by
  refine coercive U comm n T hinj hrank (A := 1/γ₀) (δ := 2*ε/γ₀) (by positivity) ?_ ?_
  · rw [← mul_div_assoc, div_le_iff₀ hγ]
    linarith
  · intro i hi x
    have hpair := (abs_le.mp (cross i hi x)).1
    have hsum := norm_add_sq_real (T (x - (U i).starProjection x)) (T ((U i).starProjection x))
    rw [← map_add T, sub_add_cancel] at hsum
    have hl := high i hi x
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, le_div_iff₀ hγ]
    linarith only [hl, hsum, hpair, sq_nonneg ‖T ((U i).starProjection x)‖]

end Coercivity
#print axioms Coercivity.telescope
#print axioms Coercivity.no_minimizer
#print axioms Coercivity.coercive
#print axioms Coercivity.from_cross
