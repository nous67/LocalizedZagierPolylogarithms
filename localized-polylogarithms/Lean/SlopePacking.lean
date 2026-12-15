import IdealPacking

/-!
# Weighted packing for nonzero differences of a common slope

At each dyadic scale the local bounds define an anisotropic box.
Any nonempty box containing a nonzero member of the ideal already has
enough volume to absorb the singleton term. Summing the resulting
geometric majorant only requires the weight exponent to exceed the
field degree.
-/
noncomputable section
open NumberField Finset
open scoped Classical
namespace SlopePacking

/-- Abstract dyadic summation. No a priori bound on the radii is needed. -/
theorem dyadic {α : Type*} (s : Finset α) (δ : α → ℝ) {M d : ℕ} (hM : d < M)
    {A : ℝ} (hA : 0 ≤ A) (hδ : ∀ x ∈ s, 0 ≤ δ x)
    (hcount : ∀ n : ℕ, ∀ t ⊆ s, (∀ x ∈ t, 1 + δ x ≤ (2:ℝ)^(n+1)) →
      (t.card : ℝ) ≤ A * ((2:ℝ)^n)^d) :
    ∑ x ∈ s, (3 / (1 + δ x))^M ≤ 2 * 3^M * A := by
  have hex (x : α) (hx : x ∈ s) := exists_nat_pow_near
    (le_add_of_nonneg_right (a := (1:ℝ)) (hδ x hx)) (by norm_num : (1:ℝ) < 2)
  let j := fun x => if hx : x ∈ s then (hex x hx).choose else 0
  have hj (x : α) (hx : x ∈ s) : (2:ℝ)^(j x) ≤ 1 + δ x ∧ 1 + δ x < (2:ℝ)^(j x+1) := by
    simp only [j,dif_pos hx]
    exact (hex x hx).choose_spec
  have band (n : ℕ) :
      (∑ x ∈ s with j x = n, (3 / (1 + δ x))^M) ≤ (A*3^M)*(1/2:ℝ)^n := by
    let u := s.filter (fun x => j x = n)
    have mem (x : α) (hx : x ∈ u) : (2:ℝ)^n ≤ 1 + δ x ∧ 1 + δ x < (2:ℝ)^(n+1) := by
      rw [← (mem_filter.mp hx).2]
      exact hj x (mem_filter.mp hx).1
    have hc := hcount n u (filter_subset _ _) (fun x hx => (mem x hx).2.le)
    let r := (2:ℝ)^n
    have hr : 1 ≤ r := one_le_pow₀ (by norm_num)
    have hp := zero_lt_one.trans_le hr
    calc
      _ ≤ ∑ _ ∈ u, (3 / r)^M := by
        refine sum_le_sum fun x hx => ?_
        have h := (mem x hx).1
        exact pow_le_pow_left₀ (div_nonneg (by norm_num) (hp.le.trans h))
          (div_le_div_of_nonneg_left (by norm_num) hp h) _
      _ = u.card * (3 / r)^M := by rw [sum_const,nsmul_eq_mul]
      _ ≤ A * r^d * (3 / r)^M := mul_le_mul_of_nonneg_right hc (by positivity)
      _ ≤ A * r^d * (3^M / r^(d+1)) := by
        rw [div_pow]
        exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (by positivity)
          (by positivity) (pow_le_pow_right₀ hr hM)) (by positivity)
      _ = (A*3^M)*(1/2:ℝ)^n := by
        rw [one_div, inv_pow, pow_succ]
        change A * r^d * (3^M / (r^d * r)) = A * 3^M * r⁻¹
        field_simp
  rw [← sum_fiberwise_of_maps_to (s := s) (t := s.image j) (g := j)
    (fun _ hx => mem_image_of_mem j hx)]
  refine (sum_le_sum (fun n _ => band n)).trans ?_
  rw [← mul_sum]
  have ht : (∑ n ∈ s.image j, (1/2:ℝ)^n) ≤ 2 :=
    (summable_geometric_two.sum_le_tsum _ (fun _ _ => by positivity)).trans_eq tsum_geometric_two
  exact (mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ A * 3^M)).trans_eq (by ring)

variable {F : Type} [Field F] [NumberField F]

/-- All radii may be distinct. Excluding zero removes the singleton term. -/
theorem box (I : Ideal (𝓞 F)) (hI : I ≠ ⊥) (s : Finset (𝓞 F))
    (hi : ∀ w ∈ s, w ∈ I) (hn : ∀ w ∈ s, w ≠ 0)
    (R : InfinitePlace F → ℝ) (hR : ∀ v, 0 ≤ R v)
    (hb : ∀ w ∈ s, ∀ v : InfinitePlace F, ‖v.embedding (algebraMap (𝓞 F) F w)‖ ≤ R v) :
    (s.card : ℝ) * Ideal.absNorm I ≤ ∏ v, (4 * R v) ^ v.mult := by
  obtain he | ⟨x,hx⟩ := s.eq_empty_or_nonempty
  · rw [he,card_empty,Nat.cast_zero,zero_mul]
    exact prod_nonneg fun v _ => pow_nonneg (mul_nonneg (by norm_num) (hR v)) _
  have hlo : (Ideal.absNorm I : ℝ) ≤ ∏ v, (4 * R v) ^ v.mult := by
    refine (Nat.cast_le.mpr (IdealPacking.lower I (hn x hx) (hi x hx))).trans ?_
    rw [IdealPacking.norm_eq]
    exact prod_le_prod (fun _ _ => pow_nonneg (norm_nonneg _) _) fun v _ =>
      pow_le_pow_left₀ (norm_nonneg _) ((hb x hx v).trans (by linarith [hR v])) _
  exact (IdealPacking.coset_box I hI s (fun _ hx _ hy => I.sub_mem (hi _ hx) (hi _ hy))
    (fun _ => 0) R hR (fun x hx v => by rw [sub_zero]; exact hb x hx v)).trans
    (max_le hlo le_rfl)

/-- Packing at a single scale, in terms of the product of local slope factors. -/
theorem scale (I : Ideal (𝓞 F)) (hI : I ≠ ⊥) (s : Finset (𝓞 F))
    {V : ℝ} (hV : 0 < V) (β : InfinitePlace F → ℝ) (n : ℕ)
    (hi : ∀ w ∈ s, w ∈ I) (hn : ∀ w ∈ s, w ≠ 0)
    (hb : ∀ w ∈ s, ∀ v : InfinitePlace F, ‖v.embedding (algebraMap (𝓞 F) F w)‖ ≤ V)
    (hs : ∀ w ∈ s, ∀ v : InfinitePlace F,
      β v * ‖v.embedding (algebraMap (𝓞 F) F w)‖ ≤ V * 2^(n+1)) :
    (s.card : ℝ) ≤ (8*V)^Module.finrank ℚ F /
      ((Ideal.absNorm I:ℝ) * ∏ v, (max 1 (β v))^v.mult) * ((2:ℝ)^n)^Module.finrank ℚ F := by
  let R (v : InfinitePlace F) := V * 2^(n+1) / max 1 (β v)
  have pos (v : InfinitePlace F) : 0 < max 1 (β v) := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hp : 0 < (Ideal.absNorm I : ℝ) :=
    Nat.cast_pos.mpr (Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp hI))
  have hB : 0 < ∏ v, (max 1 (β v))^v.mult := prod_pos fun v _ => pow_pos (pos v) _
  have hvol : (∏ v, (4 * R v) ^ v.mult) = (8*V*2^n)^Module.finrank ℚ F /
      (∏ v, (max 1 (β v))^v.mult) := by
    rw [← InfinitePlace.sum_mult_eq, ← prod_pow_eq_pow_sum, ← prod_div_distrib]
    apply prod_congr rfl
    intro v _
    rw [← div_pow]
    unfold R
    rw [← mul_div_assoc, pow_succ]
    ring
  have hpack := box I hI s hi hn R
    (fun v => div_nonneg (by positivity) (pos v).le)
    (by
      intro w hw v
      unfold R
      rw [le_div_iff₀ (pos v),mul_comm _ (max _ _),max_mul_of_nonneg _ _ (norm_nonneg _),
        one_mul]
      exact max_le ((hb w hw v).trans (le_mul_of_one_le_right hV.le (one_le_pow₀ (by norm_num))))
        (hs w hw v))
  rw [hvol,le_div_iff₀ hB, mul_pow] at hpack
  rw [div_mul_eq_mul_div,le_div_iff₀ (mul_pos hp hB),← mul_assoc]
  exact hpack

theorem bound (I : Ideal (𝓞 F)) (hI : I ≠ ⊥) (s : Finset (𝓞 F))
    {V : ℝ} (hV : 0 < V) (β : InfinitePlace F → ℝ) (δ : 𝓞 F → ℝ)
    {M : ℕ} (hM : Module.finrank ℚ F < M)
    (hi : ∀ w ∈ s, w ∈ I) (hn : ∀ w ∈ s, w ≠ 0) (hδ : ∀ w ∈ s, 0 ≤ δ w)
    (hb : ∀ w ∈ s, ∀ v : InfinitePlace F, ‖v.embedding (algebraMap (𝓞 F) F w)‖ ≤ V)
    (hs : ∀ w ∈ s, ∀ v : InfinitePlace F,
      β v * ‖v.embedding (algebraMap (𝓞 F) F w)‖ ≤ V * δ w) :
    ∑ w ∈ s, (3 / (1 + δ w))^M ≤ (2 * 3^M * 8^Module.finrank ℚ F) * V^Module.finrank ℚ F /
      ((Ideal.absNorm I:ℝ) * ∏ v, (max 1 (β v))^v.mult) := by
  let A := (8*V)^Module.finrank ℚ F / ((Ideal.absNorm I:ℝ) * ∏ v, (max 1 (β v))^v.mult)
  have ha : 0 ≤ A := div_nonneg (by positivity) (mul_nonneg (Nat.cast_nonneg _)
    (prod_nonneg fun v _ => pow_nonneg (le_trans zero_le_one (le_max_left _ _)) _))
  refine (dyadic s δ hM ha hδ ?_).trans_eq ?_
  · intro n t ht htδ
    refine scale I hI t hV β n (fun w hw => hi w (ht hw)) (fun w hw => hn w (ht hw))
      (fun w hw => hb w (ht hw)) ?_
    intro w hw v
    exact (hs w (ht hw) v).trans (mul_le_mul_of_nonneg_left
      ((le_add_of_nonneg_left zero_le_one).trans (htδ w hw)) hV.le)
  · unfold A
    rw [mul_pow]
    ring

end SlopePacking
#print axioms SlopePacking.dyadic
#print axioms SlopePacking.box
#print axioms SlopePacking.scale
#print axioms SlopePacking.bound
