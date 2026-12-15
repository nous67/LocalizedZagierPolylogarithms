import Mathlib

/-!
# Uniform discrepancies of pairwise marginal kernels

Index I consists of all pairs of a test label and a centered support set.
All component functions, including those with different support sets, are
viewed as functions on the full continuous product X. Y is the finite product.
Freezing the union of the two supports is an arbitrary map p i j from Y to A.
-/
open MeasureTheory Finset
noncomputable section
namespace MarginalControl

variable {I X Y A : Type*} [Fintype I]

def sizeSq (g : I → ℝ) : ℝ := ∑ i, g i ^ 2

def quadratic (K : I → I → ℝ) (g : I → ℝ) : ℝ :=
  ∑ i, ∑ j, K i j * (g i * g j)

theorem pointwise (g : I → ℝ) (K H : I → I → ℝ)
    {δ : ℝ} (hδ : 0 ≤ δ) (hd : ∀ i j, |K i j - H i j| ≤ δ) :
    |quadratic K g - quadratic H g| ≤ (Fintype.card I * δ) * sizeSq g := by
  have hcs : (∑ i, |g i|) ^ 2 ≤ (Fintype.card I : ℝ) * sizeSq g := by
    simpa [sizeSq, sq_abs] using
      (sum_mul_sq_le_sq_mul_sq univ (fun _ : I => (1:ℝ)) (fun i => |g i|))
  unfold quadratic
  rw [← sum_sub_distrib]
  calc
    _ ≤ ∑ i, ∑ j, δ * (|g i| * |g j|) := by
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
      rw [← sum_sub_distrib]
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_)
      rw [← sub_mul, abs_mul, abs_mul]
      exact mul_le_mul_of_nonneg_right (hd i j) (by positivity)
    _ = δ * (∑ i, |g i|) ^ 2 := by
      rw [sq, sum_mul_sum, mul_sum]
      exact sum_congr rfl fun _ _ => (mul_sum _ _ _).symm
    _ ≤ _ := (mul_le_mul_of_nonneg_left hcs hδ).trans_eq (by ring)

variable [MeasurableSpace X] {μ : Measure X}

/-- Cauchy-Schwarz gives an error controlled by the component energy, with
no bound on the pointwise sizes of the components themselves. -/
theorem discrepancy (g : X → I → ℝ) (K H : X → I → I → ℝ)
    (h₂ : ∀ i, MemLp (fun x => g x i) 2 μ)
    (hk : Integrable (fun x => quadratic (K x) (g x)) μ)
    (hh : Integrable (fun x => quadratic (H x) (g x)) μ)
    {δ : ℝ} (hδ : 0 ≤ δ) (hd : ∀ᵐ x ∂μ, ∀ i j, |K x i j - H x i j| ≤ δ) :
    |(∫ x, quadratic (K x) (g x) ∂μ) - (∫ x, quadratic (H x) (g x) ∂μ)| ≤
      (Fintype.card I * δ) * ∫ x, sizeSq (g x) ∂μ := by
  have hs : Integrable (fun x => sizeSq (g x)) μ :=
    integrable_finset_sum univ (f := fun i x => g x i ^ 2) fun i _ => (h₂ i).integrable_sq
  rw [← integral_sub hk hh, ← Real.norm_eq_abs, ← integral_const_mul]
  apply (norm_integral_le_integral_norm _).trans
  apply integral_mono_ae (hk.sub hh).norm (hs.const_mul _)
  filter_upwards [hd] with x hx
  rw [Real.norm_eq_abs]
  exact pointwise (g x) (K x) (H x) hδ hx

/-- Error for rescaling a signed discrete kernel, followed by transport.
The ratio is the marginal of the original product divided by the corrected one. -/
theorem transport_error {k t u v B ε η ω : ℝ} (hb : |k| ≤ B) (he : |t - 1| ≤ ε)
    (hd : |k - u| ≤ η) (hc : |u - v| ≤ ω) :
    |v - k * t| ≤ η + B * ε + ω := by
  have hm : |k * (t - 1)| ≤ B * ε := by
    rw [abs_mul]
    exact mul_le_mul hb he (abs_nonneg _) (le_trans (abs_nonneg _) hb)
  rw [abs_sub_comm, show k*t-v = (k-u + k*(t-1)) + (u-v) by ring]
  exact (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add hd hm)) hc)

variable [Fintype Y] [Fintype A] [DecidableEq A]

/-- The finite inputs are a factorization along the frozen fibers and the
exact unnormalized signed marginal identity. Empty fibers cause no problem. -/
theorem disintegrate (p : I → I → Y → A) (w m : Y → ℝ) (f g : Y → I → ℝ)
    (H : I → I → A → ℝ)
    (fac : ∀ i j, ∃ h : A → ℝ, ∀ y, g y i * g y j = h (p i j y))
    (marg : ∀ i j a, (∑ y ∈ univ.filter (fun y => p i j y = a), w y * (f y i * f y j))
       = H i j a * ∑ y ∈ univ.filter (fun y => p i j y = a), m y) :
    (∑ y, w y * (∑ i, f y i * g y i) ^ 2) =
      ∑ y, m y * quadratic (fun i j => H i j (p i j y)) (g y) := by
  have pair (i j : I) :
      (∑ y, w y * (f y i * g y i * (f y j * g y j))) =
      ∑ y, m y * (H i j (p i j y) * (g y i * g y j)) := by
    obtain ⟨h,he⟩ := fac i j
    rw [← sum_fiberwise univ (p i j), ← sum_fiberwise (f := fun y =>
          m y * (H i j (p i j y) * (g y i * g y j))) univ (p i j)]
    refine sum_congr rfl fun a _ => ?_
    calc
      _ = (∑ y ∈ univ.filter (fun y => p i j y = a), w y * (f y i * f y j)) * h a := by
        rw [sum_mul]
        refine sum_congr rfl fun y hy => ?_
        rw [← (mem_filter.mp hy).2, ← he]
        ring
      _ = _ := by
        rw [marg, mul_sum, sum_mul]
        refine sum_congr rfl fun y hy => ?_
        rw [he, (mem_filter.mp hy).2]
        ring
  simp only [quadratic, sq, sum_mul_sum]
  simp only [mul_sum]
  rw [sum_comm, sum_comm (s := univ) (t := univ) (f := fun y i =>
    ∑ j, m y * (H i j (p i j y) * (g y i * g y j)))]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm, sum_comm (f := fun y j => m y * (H i j (p i j y) * (g y i * g y j)))]
  exact sum_congr rfl fun j _ => pair i j

section
variable [MeasurableSpace Y] [MeasurableSingletonClass Y] [IsFiniteMeasure μ]

theorem push (T : X → Y) (ht : Measurable T) (q : Y → ℝ) :
    (∫ x, q (T x) ∂μ) = ∑ y, (μ.map T).real {y} * q y := by
  have hi : Integrable q (μ.map T) := Integrable.of_finite
  rw [← integral_map ht.aemeasurable hi.aestronglyMeasurable, integral_fintype q hi]
  simp only [smul_eq_mul]


theorem finite_pullback (T : X → Y) (ht : Measurable T) (q : Y → ℝ) :
    Integrable (fun x => q (T x)) μ := by
  have hi : Integrable q (μ.map T) := Integrable.of_finite
  exact (integrable_map_measure hi.aestronglyMeasurable ht.aemeasurable).mp hi

/-- The corrected discrete law is the pushforward under T. A common
pointwise bound δ on the transported pairwise kernels costs exactly
card(I) times δ in the coercivity constant, without a smallest atom. -/
theorem transfer (T : X → Y) (ht : Measurable T)
    (p : I → I → Y → A) (w : Y → ℝ) (f g : Y → I → ℝ)
    (H : I → I → A → ℝ) (K : X → I → I → ℝ)
    (fac : ∀ i j, ∃ h : A → ℝ, ∀ y, g y i * g y j = h (p i j y))
    (marg : ∀ i j a, (∑ y ∈ univ.filter (fun y => p i j y = a), w y * (f y i * f y j))
       = H i j a * ∑ y ∈ univ.filter (fun y => p i j y = a), (μ.map T).real {y})
    (hk : Integrable (fun x => quadratic (K x) (g (T x))) μ)
    {c δ : ℝ} (hδ : 0 ≤ δ)
    (hd : ∀ᵐ x ∂μ, ∀ i j, |K x i j - H i j (p i j (T x))| ≤ δ)
    (lower : c * (∫ x, sizeSq (g (T x)) ∂μ) ≤ ∫ x, quadratic (K x) (g (T x)) ∂μ) :
    (c - Fintype.card I * δ) * (∑ y, (μ.map T).real {y} * sizeSq (g y)) ≤
      ∑ y, w y * (∑ i, f y i * g y i) ^ 2 := by
  let L : Y → I → I → ℝ := fun y i j => H i j (p i j y)
  have h₂ (i : I) : MemLp (fun x => g (T x) i) 2 μ := by
    have hi := finite_pullback (μ := μ) T ht (fun y => g y i)
    exact (memLp_two_iff_integrable_sq hi.aestronglyMeasurable).mpr
      (finite_pullback T ht (fun y => (g y i)^2))
  have hL := finite_pullback (μ := μ) T ht (fun y => quadratic (L y) (g y))
  have hb := discrepancy (fun x => g (T x)) K (fun x => L (T x)) h₂ hk hL hδ hd
  rw [disintegrate p w (fun y => (μ.map T).real {y}) f g H fac marg,
      ← push (μ := μ) T ht (fun y => sizeSq (g y)),
      ← push (μ := μ) T ht (fun y => quadratic (L y) (g y))]
  linarith only [lower, (abs_le.mp hb).2]

end

/-- Translate a component-energy inequality back to the original masses m.
D is the squared norm of the vector of sums, and orth is the exact
Pythagorean identity for the centered decomposition under the corrected law. -/
theorem reweight (m m' D : Y → ℝ) (g : Y → I → ℝ)
    {ε b q : ℝ} (he : 0 ≤ ε) (hb : 0 ≤ b)
    (hd : ∀ y, 0 ≤ D y) (ratio : ∀ y, m y ≤ (1+ε)*m' y)
    (orth : (∑ y, m' y * D y) = ∑ y, m' y * sizeSq (g y))
    (hl : b * (∑ y, m' y * sizeSq (g y)) ≤ q) :
    b/(1+ε) * (∑ y, m y * D y) ≤ q := by
  have h : (∑ y, m y * D y) ≤ (1+ε) * ∑ y, m' y * D y := by
    rw [mul_sum]
    refine sum_le_sum fun y _ => ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (ratio y) (hd y)
  rw [orth] at h
  apply le_trans (mul_le_mul_of_nonneg_left h (div_nonneg hb (by positivity)) )
  rw [← mul_assoc, div_mul_cancel₀ b (by positivity : (1:ℝ) + ε ≠ 0)]
  exact hl

/-- A vanishing supported restriction forces every component to vanish at
every atom, assuming only positivity of the corrected masses. -/
theorem trivial_kernel (m w : Y → ℝ) (f g : Y → I → ℝ)
    {b : ℝ} (hb : 0 < b) (hm : ∀ y, 0 < m y)
    (hl : b * (∑ y, m y * sizeSq (g y)) ≤ ∑ y, w y * (∑ i, f y i * g y i) ^ 2)
    (hz : ∀ y, w y ≠ 0 → ∑ i, f y i * g y i = 0) :
    ∀ y i, g y i = 0 := by
  have hzero : (∑ y, w y * (∑ i, f y i * g y i) ^ 2) = 0 := by
    refine sum_eq_zero fun y _ => ?_
    by_cases hw : w y = 0
    · simp [hw]
    · simp [hz y hw]
  rw [hzero] at hl
  have hnon (y : Y) : 0 ≤ m y * sizeSq (g y) :=
    mul_nonneg (hm y).le (sum_nonneg fun i _ => sq_nonneg _)
  intro y i
  have hy : m y * sizeSq (g y) ≤ 0 := by
    apply (single_le_sum (f := fun z => m z * sizeSq (g z))
      (fun z _ => hnon z) (mem_univ y)).trans
    exact nonpos_of_mul_nonpos_right hl hb
  have hsq : g y i ^ 2 ≤ 0 := by
    apply (single_le_sum (f := fun j => g y j ^ 2)
      (fun _ _ => sq_nonneg _) (mem_univ i)).trans
    exact nonpos_of_mul_nonpos_right hy (hm y)
  nlinarith

end MarginalControl
#print axioms MarginalControl.discrepancy
#print axioms MarginalControl.transport_error
#print axioms MarginalControl.disintegrate
#print axioms MarginalControl.transfer
#print axioms MarginalControl.reweight
#print axioms MarginalControl.trivial_kernel

