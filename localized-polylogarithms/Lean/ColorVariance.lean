import Mathlib

/-!
# Random prime coloring on finite supports

The finite set `P` indexes the primes that occur, `C` the colors, and
`X` the candidates. A coloring is sampled uniformly from all functions
`P → C`. The random multiplier is the probability correction for all
primes of one candidate receiving a specified color.
-/

noncomputable section
namespace ColorVariance
open Finset

variable {P C X : Type*} [Fintype P] [DecidableEq P] [Fintype C] [DecidableEq C]

def multiplier (i : C) (S : Finset P) (c : P → C) : ℝ :=
  ∏ p : P, if p ∈ S then (if c p = i then (Fintype.card C : ℝ) else 0) else 1

theorem multiplier_eq (i : C) (S : Finset P) (c : P → C) :
    multiplier i S c =
    if ∀ p ∈ S, c p = i then (Fintype.card C : ℝ) ^ S.card else 0 := by
  unfold multiplier
  rw [Fintype.prod_ite_mem]
  split_ifs with h
  · rw [← prod_const]
    exact prod_congr rfl fun p hp => if_pos (h p hp)
  · push_neg at h
    obtain ⟨p,hp,hne⟩ := h
    exact prod_eq_zero hp (if_neg hne)

theorem first_moment (i : C) (S : Finset P) :
    (∑ c : P → C, multiplier i S c) = (Fintype.card (P → C) : ℝ) := by
  let f (p : P) (z : C) : ℝ :=
    if p ∈ S then (if z = i then (Fintype.card C : ℝ) else 0) else 1
  change (∑ c : P → C, ∏ p, f p (c p)) = _
  rw [← Fintype.prod_sum f]
  have h (p : P) : (∑ z, f p z) = (Fintype.card C : ℝ) := by
    by_cases hp : p ∈ S <;> simp [f,hp]
  simp_rw [h]
  simp

theorem mult_overlap (i : C) (S T : Finset P) (c : P → C) :
    multiplier i S c * multiplier i T c =
      (Fintype.card C : ℝ) ^ (S ∩ T).card * multiplier i (S ∪ T) c := by
  rw [multiplier_eq, multiplier_eq, multiplier_eq]
  have hu : (∀ p ∈ S ∪ T, c p = i) ↔
      (∀ p ∈ S, c p = i) ∧ (∀ p ∈ T, c p = i) := by
    simp only [mem_union]
    grind
  simp only [hu]
  by_cases hs : ∀ p ∈ S, c p = i
  · rw [if_pos hs]
    by_cases ht : ∀ p ∈ T, c p = i
    · rw [if_pos ht, if_pos (And.intro hs ht)]
      rw [← pow_add, ← pow_add, add_comm (S ∩ T).card, card_union_add_card_inter]
    · rw [if_neg ht, if_neg (fun h => ht h.2), mul_zero, mul_zero]
  · rw [if_neg hs, zero_mul, if_neg (fun h => hs h.1), mul_zero]

/-- The sum of centered pair products, computed over all colorings. -/
theorem covariance (i : C) (S T : Finset P) :
    (∑ c : P → C, (multiplier i S c - 1) * (multiplier i T c - 1)) =
    ((Fintype.card C : ℝ) ^ (S ∩ T).card - 1) * (Fintype.card (P → C) : ℝ) := by
  simp only [sub_mul, mul_sub, mul_one, one_mul, mult_overlap,
    sum_sub_distrib, ← mul_sum, first_moment, sum_const, card_univ, nsmul_eq_mul]
  ring

private theorem rotate {A B D : Type*} [Fintype A] [Fintype B] [Fintype D]
    (f : A → B → D → ℝ) :
    (∑ a, ∑ b, ∑ d, f a b d) = ∑ b, ∑ d, ∑ a, f a b d := by
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_comm

variable [Fintype X]

theorem variance_identity (i : C) (S : X → Finset P) (a : X → ℝ) :
    (∑ c : P → C, ((∑ x, a x * multiplier i (S x) c) - ∑ x, a x) ^ 2) =
    (∑ x, ∑ y, a x * a y * ((Fintype.card C : ℝ) ^ (S x ∩ S y).card - 1)) *
       (Fintype.card (P → C) : ℝ) := by
  have h (c : P → C) : (∑ x, a x * multiplier i (S x) c) - ∑ x, a x =
      ∑ x, a x * (multiplier i (S x) c - 1) := by
    simp only [mul_sub, mul_one, sum_sub_distrib]
  simp_rw [h, sq, sum_mul_sum]
  rw [rotate]
  simp only [sum_mul]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  simp_rw [mul_mul_mul_comm (a x) _ (a y)]
  rw [← mul_sum, covariance]
  ring

omit [DecidableEq C] in
private theorem overlap_bound (i : C) (S T : Finset P) (x y : ℝ)
    {K : ℕ} (hs : S.card ≤ K) :
    x * y * ((Fintype.card C : ℝ) ^ (S ∩ T).card - 1) ≤
      (Fintype.card C : ℝ) ^ K *
        ∑ p, (if p ∈ S then |x| else 0) * (if p ∈ T then |y| else 0) := by
  have hc : 1 ≤ (Fintype.card C : ℝ) := by
    exact_mod_cast (Fintype.card_pos_iff.mpr (show Nonempty C from ⟨i⟩))
  have hle := pow_le_pow_right₀ hc ((card_le_card inter_subset_left).trans hs :
    (S ∩ T).card ≤ K)
  have hnon : ∀ p : P, p ∈ (univ : Finset P) →
      0 ≤ (if p ∈ S then |x| else 0) * (if p ∈ T then |y| else 0) := by
    intro p _
    split_ifs <;> positivity
  rcases (S ∩ T).eq_empty_or_nonempty with h|⟨p,hp⟩
  · rw [h,card_empty,pow_zero,sub_self,mul_zero]
    exact mul_nonneg (by positivity) (sum_nonneg hnon)
  · have h1 := single_le_sum hnon (mem_univ p)
    rw [if_pos (mem_inter.mp hp).1, if_pos (mem_inter.mp hp).2] at h1
    calc
      _ ≤ |x*y| * ((Fintype.card C : ℝ) ^ (S ∩ T).card - 1) :=
          mul_le_mul_of_nonneg_right (le_abs_self _) (sub_nonneg.mpr (one_le_pow₀ hc))
      _ ≤ |x*y| * (Fintype.card C : ℝ) ^ K :=
          mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
      _ ≤ _ := by
        rw [abs_mul, mul_comm (|x| * |y|)]
        exact mul_le_mul_of_nonneg_left h1 (by positivity)

/-- Inequality (colorvar) for the uniform law on all prime colorings.
No moment or independence hypotheses are needed. -/
theorem color_variance (i : C) (S : X → Finset P) (a : X → ℝ)
    {K : ℕ} (hS : ∀ x, (S x).card ≤ K) :
    (∑ c : P → C, ((∑ x, a x * multiplier i (S x) c) - ∑ x, a x) ^ 2) /
        (Fintype.card (P → C) : ℝ) ≤
      (Fintype.card C : ℝ) ^ K * ∑ p, (∑ x with p ∈ S x, |a x|) ^ 2 := by
  have hn : 0 < (Fintype.card (P → C) : ℝ) := by
    exact_mod_cast (Fintype.card_pos_iff.mpr ⟨fun _ => i⟩)
  rw [variance_identity, mul_div_cancel_right₀ _ hn.ne']
  simp_rw [sum_filter, sq, sum_mul_sum]
  rw [rotate]
  simp only [mul_sum]
  refine sum_le_sum fun x _ => sum_le_sum fun y _ => ?_
  simpa only [mul_sum] using overlap_bound i (S x) (S y) (a x) (a y) (hS x)

/-- A single coloring controls an arbitrary finite family of tests
whenever the sum of their explicit variance bounds is below the
squared discrepancy target. The color can vary with the test. -/
theorem simultaneous {J : Type*} [Fintype J] [Nonempty C]
    (i : J → C) (S : X → Finset P) (a : J → X → ℝ)
    {K : ℕ} (hS : ∀ x, (S x).card ≤ K)
    {ε : ℝ} (he : 0 < ε)
    (ht : (∑ j, (Fintype.card C : ℝ) ^ K *
      ∑ p, (∑ x with p ∈ S x, |a j x|) ^ 2) < ε ^ 2) :
    ∃ c : P → C, ∀ j, |(∑ x, a j x * multiplier (i j) (S x) c) - ∑ x, a j x| < ε := by
  let D (j : J) (c : P → C) : ℝ :=
    (∑ x, a j x * multiplier (i j) (S x) c) - ∑ x, a j x
  have hn : 0 < (Fintype.card (P → C) : ℝ) := by positivity
  have hupper : (∑ c, ∑ j, D j c ^ 2) < ε ^ 2 * (Fintype.card (P → C) : ℝ) := by
    rw [sum_comm]
    apply lt_of_le_of_lt _ (mul_lt_mul_of_pos_right ht hn)
    rw [sum_mul]
    exact sum_le_sum fun j _ => (div_le_iff₀ hn).mp (color_variance (i j) S (a j) hS)
  by_contra! hbad
  apply hupper.not_ge
  calc
    _ = ∑ _c : P → C, ε ^ 2 := by simp [mul_comm]
    _ ≤ _ := by
      refine sum_le_sum fun c _ => ?_
      obtain ⟨j,hj⟩ := hbad c
      have hj' : ε ^ 2 ≤ |D j c| ^ 2 := pow_le_pow_left₀ he.le hj 2
      rw [sq_abs] at hj'
      exact hj'.trans (single_le_sum (fun k _ => sq_nonneg (D k c)) (mem_univ j))

end ColorVariance

#print axioms ColorVariance.multiplier_eq
#print axioms ColorVariance.first_moment
#print axioms ColorVariance.covariance
#print axioms ColorVariance.color_variance

#print axioms ColorVariance.simultaneous
