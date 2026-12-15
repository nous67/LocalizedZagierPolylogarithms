import GlobalSieve
import LabelGrid

/-!
# Lipschitz quadrature in integral-basis coordinates

A rectangle discrepancy bound at the unit ideal controls complex tests
on the continuous support. The cells are half-open, including a final
cell for a sample at the top edge. Choosing representatives in the
support avoids imposing any hypothesis on the extension of a test.
-/

noncomputable section
open NumberField Finset MeasureTheory
open scoped Classical
namespace GridIntegral
open GlobalSieve AmbientTile

variable {J C : Type*} [Fintype J]

/-- The density hypothesis places almost every point in the given compact set. -/
theorem ae_support (P : Family J C) (i : C) : ∀ᵐ y ∂P.μ i, y ∈ P.Z i := by
  letI := P.prob i
  rw [ae_iff]
  change P.μ i (P.Z i)ᶜ = 0
  rw [← measureReal_eq_zero_iff, P.density i _ (P.compact i).measurableSet.compl]
  exact setIntegral_eq_zero_of_forall_eq_zero (P.off i)

/-- Continuity on the support suffices for integrability. -/
theorem integrable (P : Family J C) (i : C) {Z : (J → ℝ) → ℂ}
    (hc : ContinuousOn Z (P.Z i)) : Integrable Z (P.μ i) := by
  letI := P.prob i
  have hi : IntegrableOn Z (P.Z i) (P.μ i) := hc.integrableOn_compact (P.compact i)
  refine (hi.integrable_indicator (P.compact i).measurableSet).congr ?_
  filter_upwards [ae_support P i] with y hy
  exact Set.indicator_of_mem hy _

private def step {R η : ℝ} (a : LabelGrid.Code J R η → ℂ) (y : J → ℝ) :=
  ∑ k, (LabelGrid.region k).indicator (fun _ => a k) y

private theorem choose (P : Family J C) (i : C) {η L : ℝ} (hη : 0 < η) (hL : 0 ≤ L)
    (Z : (J → ℝ) → ℂ) (hZ : ∀ y ∈ P.Z i, ‖Z y‖ ≤ 1)
    (hl : ∀ y ∈ P.Z i, ∀ z ∈ P.Z i, ‖Z y - Z z‖ ≤ L * dist y z) :
    ∃ a : LabelGrid.Code J P.R η → ℂ, (∀ k, ‖a k‖ ≤ 1) ∧
      ∀ y ∈ P.Z i, ‖Z y - step a y‖ ≤ L * η := by
  let z := fun y : ↥(P.Z i) => y.val
  have hb (y : ↥(P.Z i)) (j : J) : |z y j| ≤ P.R := by
    rw [← Real.norm_eq_abs]
    exact (norm_le_pi_norm (z y) j).trans (P.bound i y.val y.property)
  obtain ⟨f,hf,herr⟩ := LabelGrid.approximate z hη hb
    (fun p : ↥(P.Z i) × Unit => Z p.1.val) hL (fun p => hZ _ p.1.property)
    (fun y z _ => hl _ y.property _ z.property)
  refine ⟨fun k => f k (), fun k => hf k (), ?_⟩
  intro y hy
  let t : ↥(P.Z i) := ⟨y,hy⟩
  unfold step
  rw [sum_eq_single (LabelGrid.index z hη hb t)]
  · rw [Set.indicator_of_mem ((LabelGrid.mem_iff z hη hb t _).mpr rfl)]
    exact herr (t,())
  · intro k _ hne
    exact Set.indicator_of_notMem (mt (LabelGrid.mem_iff z hη hb t k).mp (Ne.symm hne)) _
  · simp

private theorem step_integral {R η : ℝ} (a : LabelGrid.Code J R η → ℂ)
    (μ : Measure (J → ℝ)) [IsProbabilityMeasure μ] :
    Integrable (step a) μ ∧
      (∫ y, step a y ∂μ) = ∑ k, (μ.real (LabelGrid.region k) : ℂ) * a k := by
  have hi (k) (_ : k ∈ univ) :
      Integrable ((LabelGrid.region k).indicator (fun _ => a k)) μ :=
    (integrable_const _).indicator (LabelGrid.measurable k)
  refine ⟨integrable_finset_sum _ hi, ?_⟩
  unfold step
  rw [integral_finset_sum _ hi]
  exact sum_congr rfl fun k _ => by
    rw [integral_indicator_const _ (LabelGrid.measurable k), Complex.real_smul]

private theorem step_sum {α : Type*} {R η : ℝ} (a : LabelGrid.Code J R η → ℂ)
    (S : Finset α) (w : α → ℝ) (z : α → J → ℝ) :
    (∑ x ∈ S, (w x : ℂ) * step a (z x)) =
      ∑ k, ((∑ x ∈ S with z x ∈ LabelGrid.region k, w x : ℝ) : ℂ) * a k := by
  simp only [step, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun k _ => ?_
  rw [Complex.ofReal_sum, sum_mul, sum_filter]
  refine sum_congr rfl fun x _ => ?_
  by_cases h : z x ∈ LabelGrid.region k <;> simp [h]

variable {F : Type} [Field F] [NumberField F] {b : Module.Basis J ℤ (𝓞 F)}
    {P : Family J C} {H W cap X ε : ℝ} {S : C → Finset (𝓞 F)} {w : C → 𝓞 F → ℝ}

/-- Modulus one gives ordinary rectangle discrepancy. -/
theorem rectangle (G : Discrete b P H W cap X ε S w) (hx : 1 ≤ X) (i : C)
    (A : Set (J → ℝ)) (hA : MeasurableSet A) (l r : J → ℝ) (hr : BoxLoss.Rectangle A l r) :
    |(∑ x ∈ S i with scaled b H x ∈ A, w i x) - (P.μ i).real A| ≤ ε := by
  let q : Ideal (𝓞 F) := ⊤
  letI : Subsingleton (𝓞 F ⧸ q) := Ideal.Quotient.subsingleton_iff.mpr rfl
  have hq : (Ideal.absNorm q : ℝ) ≤ X := by simpa [q, Ideal.absNorm_top] using hx
  have h := G.bound i q top_ne_bot hq 1 isUnit_one A hA l r hr
  have he (x : 𝓞 F) : Ideal.Quotient.mk q x = 1 := Subsingleton.elim _ _
  simpa only [he, true_and, Nat.card_unique, Nat.cast_one, div_one, one_mul] using h

/-- Quadrature for each label. Both the norm and the Lipschitz bound
are only required on its support. The error is uniform in the label. -/
theorem approximate (G : Discrete b P H W cap X ε S w) (hx : 1 ≤ X) (i : C)
    {η L : ℝ} (hη : 0 < η) (hL : 0 ≤ L)
    (Z : (J → ℝ) → ℂ) (hZ : ∀ y ∈ P.Z i, ‖Z y‖ ≤ 1)
    (hl : ∀ y ∈ P.Z i, ∀ z ∈ P.Z i, ‖Z y - Z z‖ ≤ L * dist y z) :
    ‖(∑ x ∈ S i, (w i x : ℂ) * Z (scaled b H x)) - ∫ y, Z y ∂P.μ i‖ ≤
      2*L*η + ((⌊2*P.R/η⌋₊:ℝ)+1)^Fintype.card J*ε := by
  letI := P.prob i
  have hc : LipschitzOnWith ⟨L,hL⟩ Z (P.Z i) :=
    LipschitzOnWith.of_dist_le_mul fun y hy z hz => by
      rw [dist_eq_norm]
      exact hl y hy z hz
  have hi := integrable P i hc.continuousOn
  obtain ⟨a,ha,herr⟩ := choose P i hη hL Z hZ hl
  obtain ⟨hi',hstep⟩ := step_integral a (P.μ i)
  let A := fun g : (J → ℝ) → ℂ => ∑ x ∈ S i, (w i x : ℂ) * g (scaled b H x)
  let B := fun g : (J → ℝ) → ℂ => ∫ y, g y ∂P.μ i
  have h₁ : dist (A Z) (A (step a)) ≤ L * η := by
    unfold A
    rw [dist_eq_norm, ← sum_sub_distrib]
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ x ∈ S i, w i x * (L*η) := by
        refine sum_le_sum fun x hx => ?_
        have hw := (G.atom i x hx).1.le
        rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hw]
        exact mul_le_mul_of_nonneg_left (herr _ (G.valid i x hx).2.2) hw
      _ = L*η := by rw [← sum_mul, G.total, one_mul]
  have h₂ : dist (A (step a)) (B (step a)) ≤ ((⌊2*P.R/η⌋₊:ℝ)+1)^Fintype.card J*ε := by
    unfold A B
    rw [dist_eq_norm, step_sum a (S i) (w i) (scaled b H), hstep, ← sum_sub_distrib]
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ _k : LabelGrid.Code J P.R η, ε := by
        refine sum_le_sum fun k _ => ?_
        rw [← sub_mul, ← Complex.ofReal_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs]
        exact (mul_le_of_le_one_right (abs_nonneg _) (ha k)).trans
          (rectangle G hx i _ (LabelGrid.measurable k) _ _ (LabelGrid.rectangle k))
      _ = _ := by
        rw [sum_const, card_univ, nsmul_eq_mul, LabelGrid.card_code,
          Nat.cast_pow, Nat.cast_add, Nat.cast_one]
  have h₃ : dist (B Z) (B (step a)) ≤ L * η := by
    unfold B
    rw [dist_eq_norm, ← integral_sub hi hi']
    have he : ∀ᵐ y ∂P.μ i, ‖Z y - step a y‖ ≤ L * η :=
      (ae_support P i).mono herr
    simpa using norm_integral_le_of_norm_le_const he
  change ‖A Z - B Z‖ ≤ _
  rw [← dist_eq_norm]
  have h₄ := dist_triangle (A Z) (A (step a)) (B Z)
  have h₅ := dist_triangle (A (step a)) (B (step a)) (B Z)
  rw [dist_comm] at h₃
  linarith only [h₁,h₂,h₃,h₄,h₅]

end GridIntegral
#print axioms GridIntegral.ae_support
#print axioms GridIntegral.integrable
#print axioms GridIntegral.rectangle
#print axioms GridIntegral.approximate
