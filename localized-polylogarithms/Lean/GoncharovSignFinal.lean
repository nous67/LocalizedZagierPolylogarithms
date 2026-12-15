import GoncharovSign

/-!
# Vanishing on totally positive arguments implies global vanishing

The five-term relation gives the two-term distribution law by applying
it to x² and x. Vanishing on nonzero squares then gives oddness, which
together with reflection gives translation invariance by one.
-/
namespace GoncharovDilogr.FiveRelation
open Filter

variable {F V I : Type} [Field F] [Infinite F] [AddCommGroup V] [Module ℚ V]
  {f : F → V} (h : FiveRelation f) (h₀ : f 0 = 0) (h₁ : f 1 = 0)
include h h₀ h₁

theorem square_distribution (x : F) : f (x^2) = (2:ℚ) • (f x + f (-x)) := by
  have hn : f (-1) = 0 := by
    have hi := h.inv_all h₀ h₁ (-1)
    rw [inv_neg,inv_one] at hi
    have he : (2:ℚ) • f (-1) = 0 := by
      rw [two_smul]
      exact eq_neg_iff_add_eq_zero.mp hi
    exact (smul_eq_zero.mp he).resolve_left (by norm_num)
  by_cases hx : x = 0
  · simp [hx,h₀]
  by_cases h1 : x = 1
  · simp [h1,h₁,hn]
  by_cases hm : x = -1
  · simp [hm,h₁,hn]
  have hs : x^2 ≠ 1 := by
    intro he
    exact (sq_eq_one_iff.mp he).elim h1 hm
  have hd : x^2 ≠ x := by
    intro he
    rw [sq] at he
    exact h1 (mul_left_cancel₀ hx (he.trans (mul_one x).symm))
  have hu : x / x^2 = x⁻¹ := by field_simp
  have hv : (1-x^2)/(1-x) = 1-(-x) := by
    rw [div_eq_iff (sub_ne_zero.mpr (Ne.symm h1))]
    ring
  have hw : x⁻¹ * (1-(-x)) = 1-(-x)⁻¹ := by
    rw [inv_neg]
    field_simp
    ring
  have e := h (x^2) x (pow_ne_zero _ hx) hs hx h1 hd
  rw [hu,hv,hw,h.inv_all h₀ h₁ x,h.reflect_all h₀ h₁ ((-x)⁻¹),
    h.inv_all h₀ h₁ (-x),neg_neg,h.reflect_all h₀ h₁ (-x)] at e
  rw [two_smul]
  apply sub_eq_zero.mp
  refine Eq.trans ?_ e
  abel

theorem odd_of_squares (hs : ∀ x : F, f (x^2) = 0) (x : F) : f (-x) = -f x := by
  have hh := hs x
  rw [h.square_distribution h₀ h₁ x] at hh
  exact eq_neg_of_add_eq_zero_right ((smul_eq_zero.mp hh).resolve_left (by norm_num))

theorem nat_shift_of_squares (hs : ∀ x : F, f (x^2) = 0) (x : F) (n : ℕ) :
    f (x+n) = f x := by
  have step (y : F) : f (y+1) = f y := by
    rw [show y+1 = 1-(-y) by ring,h.reflect_all h₀ h₁,h.odd_of_squares h₀ h₁ hs,neg_neg]
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.cast_succ,← add_assoc,step,ih]

variable [Fintype I]

omit h h₀ h₁ in
theorem zero_of_positive (h : FiveRelation f) (ρ : I → F →+* ℝ)
    (h₀ : f 0 = 0) (h₁ : f 1 = 0)
    (hp : ∀ x : F, (∀ i, 0 < ρ i x) → f x = 0) (x : F) : f x = 0 := by
  have hs (y : F) : f (y^2) = 0 := by
    by_cases hy : y = 0
    · simp [hy,h₀]
    apply hp
    intro i
    rw [map_pow]
    exact sq_pos_of_ne_zero ((map_ne_zero (ρ i)).mpr hy)
  have ht : ∀ᶠ n : ℕ in atTop, ∀ i, -(ρ i x) < (n : ℝ) :=
    eventually_all.mpr fun i => tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop _)
  obtain ⟨n,hn⟩ := ht.exists
  rw [← h.nat_shift_of_squares h₀ h₁ hs x n]
  apply hp
  intro i
  rw [map_add,map_natCast]
  linarith [hn i]

end GoncharovDilogr.FiveRelation
open GoncharovDilogr.FiveRelation
#print axioms square_distribution
#print axioms odd_of_squares
#print axioms nat_shift_of_squares
#print axioms zero_of_positive
