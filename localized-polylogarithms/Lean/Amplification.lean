import AlmostBessel

/-!
# Amplification on a finite set

Repeated independent choices are pushed forward to a finite cube. A character
on the cube pulls back to a product of copies of the same site character.
The normalized Gram estimate then bounds the number of large correlations.
-/

open scoped BigOperators InnerProductSpace ComplexConjugate

namespace Amplification

variable {X Y ι : Type*} [Fintype X] [Fintype Y] {k : ℕ}

/-- Product mass in a fiber, with repetitions allowed. -/
noncomputable def mass [DecidableEq X] (p : (Fin k → Y) → X) (a : Y → ℝ) (x : X) : ℝ :=
  ∑ y : Fin k → Y, if p y = x then ∏ i, a (y i) else 0

/-- A character correlation on the product is a power of the site correlation. -/
theorem power [DecidableEq X] (p : (Fin k → Y) → X) (a : Y → ℝ)
    (χ : X → ℂ) (ψ : Y → ℂ) (hm : ∀ y, χ (p y) = ∏ i, ψ (y i)) :
    ∑ x, (mass p a x : ℂ) * χ x = (∑ y, (a y : ℂ) * ψ y) ^ k := by
  classical
  unfold mass
  simp only [Complex.ofReal_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  calc
    _ = ∑ y : Fin k → Y, ∏ i, ((a (y i) : ℂ) * ψ (y i)) := by
      apply Finset.sum_congr rfl
      intro y _
      rw [Finset.sum_eq_single (p y)]
      · simp [hm y, Finset.prod_mul_distrib]
      · intro x _ hx
        simp [Ne.symm hx]
      · simp
    _ = _ := by
      simpa using (Fintype.prod_sum (κ := fun _ : Fin k => Y)
        (fun _ y => (a y : ℂ) * ψ y)).symm

/-- Convert the normalized counting measure on X to the ordinary
Euclidean inner product by inverse scalings of the two vectors. -/
theorem cube_bound [Nonempty X] (s : Finset ι) (χ : ι → X → ℂ) (b : X → ℝ)
    {M ε D : ℝ} (hb : ∀ x, 0 ≤ b x) (hM : ∀ x, b x ≤ M)
    (ht : ∑ x, b x ≤ 1) (hε : 0 ≤ ε) (hD : 0 < D)
    (hχ : ∀ i ∈ s, ∀ x, ‖χ i x‖ ≤ 1)
    (hoff : ∀ i ∈ s, ∀ j ∈ s, i ≠ j →
      ‖∑ x, χ j x * conj (χ i x)‖ / (Fintype.card X : ℝ) ≤ ε)
    (hcorr : ∀ i ∈ s, D ≤ ‖∑ x, (b x : ℂ) * χ i x‖)
    (hsmall : ε * ((Fintype.card X : ℝ) * M) ≤ D ^ 2 / 2) :
    (s.card : ℝ) ≤ 2 * ((Fintype.card X : ℝ) * M) / D ^ 2 := by
  let n := (Fintype.card X : ℝ)
  have hn : 0 < n := by unfold n; exact_mod_cast (Fintype.card_pos (α := X))
  let c := Real.sqrt n
  have hc : 0 < c := Real.sqrt_pos.mpr hn
  have hc2 : c ^ 2 = n := Real.sq_sqrt hn.le
  have hcz : (c : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
  have hm : 0 ≤ M := (hb (Classical.arbitrary X)).trans (hM _)
  let w : EuclideanSpace ℂ X := WithLp.toLp 2 (fun x => (b x : ℂ))
  let u : ι → EuclideanSpace ℂ X := fun i => WithLp.toLp 2 (χ i)
  let h := (c : ℂ) • w
  let v := fun i => (c : ℂ)⁻¹ • u i
  have hw : ‖w‖ ^ 2 ≤ M := by
    rw [EuclideanSpace.norm_sq_eq]
    calc
      _ ≤ ∑ x, M * b x := by
        apply Finset.sum_le_sum
        intro x _
        dsimp only [w]
        rw [PiLp.toLp_apply, Complex.norm_real, Real.norm_of_nonneg (hb x), sq]
        exact mul_le_mul_of_nonneg_right (hM x) (hb x)
      _ = M * ∑ x, b x := (Finset.mul_sum _ _ _).symm
      _ ≤ M := by simpa using mul_le_mul_of_nonneg_left ht hm
  have hh : ‖h‖ ^ 2 ≤ n * M := by
    dsimp only [h]
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hc.le, mul_pow, hc2]
    exact mul_le_mul_of_nonneg_left hw hn.le
  have hv (i : ι) (hi : i ∈ s) : ‖v i‖ ≤ 1 := by
    have hu : ‖u i‖ ^ 2 ≤ n := by
      rw [EuclideanSpace.norm_sq_eq]
      calc
        _ ≤ ∑ _x : X, (1 : ℝ) := by
          apply Finset.sum_le_sum
          intro x _
          exact pow_le_one₀ (norm_nonneg _) (hχ i hi x)
        _ = n := by simp [n]
    have hu' : ‖u i‖ ≤ c := (sq_le_sq₀ (norm_nonneg _) hc.le).mp (hu.trans_eq hc2.symm)
    dsimp only [v]
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hc.le]
    exact (mul_le_mul_of_nonneg_left hu' (by positivity : 0 ≤ c⁻¹)).trans_eq
      (inv_mul_cancel₀ hc.ne')
  have ho (i : ι) (hi : i ∈ s) (j : ι) (hj : j ∈ s) (hne : i ≠ j) :
      ‖⟪v i, v j⟫_ℂ‖ ≤ ε := by
    dsimp only [v]
    rw [inner_smul_left, inner_smul_right, norm_mul, norm_mul, Complex.norm_conj,
      norm_inv, Complex.norm_real, Real.norm_of_nonneg hc.le, ← mul_assoc, ← sq,
      inv_pow, hc2, ← div_eq_inv_mul]
    simpa [u, n, PiLp.inner_apply] using hoff i hi j hj hne
  have hl (i : ι) (hi : i ∈ s) : D ≤ ‖⟪h, v i⟫_ℂ‖ := by
    dsimp only [h, v]
    rw [inner_smul_left, inner_smul_right, Complex.conj_ofReal, ← mul_assoc,
      mul_inv_cancel₀ hcz, one_mul]
    simpa [w, u, PiLp.inner_apply, mul_comm] using hcorr i hi
  exact AlmostBessel.card_bound s v h hε hD hh hv ho hl hsmall

/-- Large site correlations among a finite collection of character tests.
Here M is an upper bound for the mass of any single product. -/
theorem card_bound [Nonempty X] [DecidableEq X] (s : Finset ι)
    (p : (Fin k → Y) → X) (a : Y → ℝ) (χ : ι → X → ℂ) (ψ : ι → Y → ℂ)
    {M ε δ : ℝ} (ha : ∀ y, 0 ≤ a y) (hM : ∀ x, mass p a x ≤ M)
    (ht : ∑ x, mass p a x ≤ 1) (hε : 0 ≤ ε) (hδ : 0 < δ)
    (hχ : ∀ i ∈ s, ∀ x, ‖χ i x‖ ≤ 1)
    (hm : ∀ i ∈ s, ∀ y, χ i (p y) = ∏ j, ψ i (y j))
    (hoff : ∀ i ∈ s, ∀ j ∈ s, i ≠ j →
      ‖∑ x, χ j x * conj (χ i x)‖ / (Fintype.card X : ℝ) ≤ ε)
    (hcorr : ∀ i ∈ s, δ ≤ ‖∑ y, (a y : ℂ) * ψ i y‖)
    (hsmall : ε * ((Fintype.card X : ℝ) * M) ≤ δ ^ (2 * k) / 2) :
    (s.card : ℝ) ≤ 2 * ((Fintype.card X : ℝ) * M) / δ ^ (2 * k) := by
  have hb (x : X) : 0 ≤ mass p a x := by
    apply Finset.sum_nonneg
    intro y _
    split
    · exact Finset.prod_nonneg (fun i _ => ha (y i))
    · exact le_rfl
  rw [Nat.mul_comm 2 k, pow_mul] at hsmall ⊢
  refine cube_bound s χ (mass p a) hb hM ht hε (pow_pos hδ k) hχ hoff ?_ hsmall
  intro i hi
  rw [power p a (χ i) (ψ i) (hm i hi), norm_pow]
  exact pow_le_pow_left₀ hδ.le (hcorr i hi) k

end Amplification
