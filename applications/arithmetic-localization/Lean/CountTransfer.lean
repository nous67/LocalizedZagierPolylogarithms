import MatrixTransfer

/-! Arithmetic Localization §9. Applying the main project's quotient
estimate directly to the original counting measure avoids perturbing
any free-position laws. Only the prescribed cylinder masses are compared. -/
noncomputable section
open MeasureTheory Finset MarginalControl FiniteANOVA PairTransfer KernelAssembly
set_option maxHeartbeats 2100000

namespace ArithmeticLocalization
variable {I B J R U Z : Type}

theorem normalized_error {N m m' S k K B e ε ω : ℝ} (hm : 0 < m) (hs : 0 < S)
    (count : |N / m - S * k| ≤ S * e)
    (ratio : |m / m' - 1| ≤ ε) (bound : |k| ≤ B) (modulus : |K - k| ≤ ω) :
    |K - N / S / m'| ≤ ω + e + (B + e) * ε := by
  refine quotient_error hm ?_ ratio bound modulus
  have he : |N / S / m - k| ≤ e := by
    rw [div_right_comm, div_sub' hs.ne', abs_div, abs_of_pos hs, div_le_iff₀ hs, mul_comm e]
    exact count
  rwa [div_sub' hm.ne', abs_div, abs_of_pos hm, div_le_iff₀ hm, mul_comm m k] at he


variable {ι A E : Type} [Fintype I] [DecidableEq I] [Fintype B]
    [MeasurableSpace B] [MeasurableSingletonClass B] [Fintype J] [Fintype R]
    [Fintype U] [DecidableEq U] [MeasurableSpace Z] {μ : Measure Z} [IsFiniteMeasure μ]

/-- Use the original count weights for the discrete quadratic form.
Only the denominator of a marginal uses the transported law. -/
def gridOfCounts (D : Samples ι A J R) (n : ℕ) (pos : E → I → B) (sample : E → A)
    (weight : (I → B) → Point ι) (agree : ∀ e, weight (pos e) = D.z (sample e))
    (add : ∀ j, Low 1 (fun m => weight m j))
    (T : Z → I → B) (ht : Measurable T) (hm : ∀ y, 0 < (μ.map T).real {y})
    (v : I → B → ℝ) (hv : ∀ i, ∑ a, v i a = 1)
    (w : (I → B) → ℝ) (F : R → (I → B) → J → ℝ)
    (support : ∀ y, w y ≠ 0 → ∃ e, pos e = y ∧ ∀ r t,
        (∑ j, F r y j * t j) = D.obs (sample e) t r)
    (p : (J × Supports I n) → (J × Supports I n) → (I → B) → U)
    (hp : ∀ i j, KernelAssembly.Freezes (p i j) (i.2.val ∪ j.2.val))
    (ν : I → B → ℝ) (hν : ∀ i, ∑ b, ν i b = 1) (hpos : ∀ i b, 0 < ν i b)
    (k : (J × Supports I n) → (J × Supports I n) → U → ℝ)
    (K : Z → (J × Supports I n) → (J × Supports I n) → ℝ)
    {S e ε ω M c : ℝ} (hs : 0 < S)
    (counts : ∀ i j (u : I → B),
      |(∑ r, ∑ y ∈ univ.filter (fun y => p i j y = p i j u),
         w y * (F r y i.1 * F r y j.1)) /
        (∏ l ∈ i.2.val ∪ j.2.val, ν l (u l)) - S * k i j (p i j u)| ≤ S * e)
    (ratio : ∀ s (y : I → B), |(∏ i ∈ s, ν i (y i)) /
      (μ.map T).real (CellTransport.cylinder s y) - 1| ≤ ε)
    (bound : ∀ i j u, |k i j (p i j u)| ≤ M)
    (modulus : ∀ᵐ z ∂μ, ∀ i j, |K z i j - k i j (p i j (T z))| ≤ ω)
    (hδ : 0 ≤ ω + e + (M + e) * ε)
    (hgap : Fintype.card (J × Supports I n) * (ω + e + (M + e) * ε) < c)
    (lower : ∀ g : (I → B) → (J × Supports I n) → ℝ, Pieces (α := fun _ => B) v g →
      Integrable (fun z => quadratic (K z) (g (T z))) μ ∧
      c * (∫ z, sizeSq (g (T z)) ∂μ) ≤ ∫ z, quadratic (K z) (g (T z)) ∂μ) :
    Grid D n := by
  let m (y : I → B) := (μ.map T).real {y}
  let H (r : R) (i j : J × Supports I n) (a : U) :=
    mass (p i j) (fun y => (w y / S) * (F r y i.1 * F r y j.1)) a / mass (p i j) m a
  refine gridOfMarginals D n pos sample weight agree add T ht hm v hv
    (fun y => w y / S) F ?_ p hp H K ?_ hδ hgap ?_ lower
  · exact fun y hy => support y (fun h => hy (by simp only [h, zero_div]))
  · intro r i j a
    unfold H
    simp only [← mass_eq_sum]
    exact quotient_identity _ _ _ hm _
  · filter_upwards [modulus] with z hz i j
    have hr := cylinder_ratio (α := fun _ : I => B) ν hν (μ.map T) ratio
      (p i j) _ (hp i j) (T z)
    rw [raw_cylinder _ _ (hp i j) ν hν] at hr
    have he := normalized_error (prod_pos (fun l _ => hpos l (T z l))) hs
      (counts i j (T z)) hr (bound i j (T z)) (hz i j)
    unfold H
    rw [← sum_div]
    convert he using 4
    simp only [mass_eq_sum, sum_div, div_mul_eq_mul_div]

end ArithmeticLocalization
#print axioms ArithmeticLocalization.gridOfCounts
