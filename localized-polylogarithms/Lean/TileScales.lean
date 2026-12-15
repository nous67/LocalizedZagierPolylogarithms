import Mathlib

/-!
# Finite-scale inequalities for the tile and support arguments

The integer side length uses a ceiling. The upper estimate for it costs
a factor of two, absorbed before passing to rates in the mesh estimate.
-/

noncomputable section
open Filter Real

namespace TileScales

def tau (t : ℕ) : ℝ := (t:ℝ) ^ (3/2 : ℝ)
def height (t : ℕ) := Real.exp (10 * (t:ℝ)^3)
def side (d t : ℕ) : ℕ := ⌈height t * Real.exp (-tau t / (2 * ((d:ℝ) + 1)))⌉₊

private theorem eventually_cast (x : ℝ) : ∀ᶠ t : ℕ in atTop, x ≤ (t:ℝ) :=
  (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_ge_atTop x)

private theorem le_exp_self (x : ℝ) : x ≤ exp x :=
  (le_add_of_nonneg_right zero_le_one).trans (add_one_le_exp _)

/-- The modulus cutoff is below the prime cutoff, and the number of
tests lies under a single quadratic exponential. -/
theorem tests {D B : ℝ} (hD : 0 ≤ D) (hB : 0 ≤ B) :
    ∀ᶠ t : ℕ in atTop, exp (B*t) ≤ exp ((t:ℝ)^2) ∧
      D*exp ((t:ℝ)^2/8)*(D*exp (3*B*t)+1) ≤ exp ((t:ℝ)^2/4) := by
  filter_upwards [eventually_cast 1, eventually_cast B,
    eventually_cast (8 * (D*(D+1)+3*B))] with t ht hb hd
  have hp : 0 ≤ (t:ℝ) := by positivity
  refine ⟨exp_le_exp.mpr (by rw [sq]; exact mul_le_mul_of_nonneg_right hb hp), ?_⟩
  have hc : D * exp (3*B*t) + 1 ≤ (D+1) * exp (3*B*t) := by
    rw [add_mul, one_mul]
    exact add_le_add le_rfl (one_le_exp (by positivity))
  calc
    _ ≤ D * exp ((t:ℝ)^2/8) * ((D+1) * exp (3*B*t)) :=
      mul_le_mul_of_nonneg_left hc (by positivity)
    _ = D * (D+1) * (exp ((t:ℝ)^2/8) * exp (3*B*t)) := by ring
    _ ≤ exp (D * (D+1)) * (exp ((t:ℝ)^2/8) * exp (3*B*t)) :=
      mul_le_mul_of_nonneg_right (le_exp_self _) (by positivity)
    _ ≤ _ := by
      rw [← Real.exp_add, ← Real.exp_add, exp_le_exp]
      have hm := mul_le_mul_of_nonneg_right hd hp
      have hd' := mul_le_mul_of_nonneg_left ht (show 0 ≤ D*(D+1) by positivity)
      linarith only [hm, hd']

theorem tau_eq {t : ℕ} (ht : 0 < (t:ℝ)) : tau t = (t:ℝ)*√(t:ℝ) := by
  rw [tau, show (3/2:ℝ) = 1 + 1/2 by norm_num, Real.rpow_add ht,
    Real.rpow_one, Real.sqrt_eq_rpow]

theorem tau_small {t : ℕ} (ht : 256 ≤ (t:ℝ)) : 16 * tau t ≤ (t:ℝ)^2 := by
  have hp : 0 < (t:ℝ) := by linarith
  have hs : 16 ≤ √(t:ℝ) := le_sqrt_of_sq_le (by linarith only [ht])
  rw [tau_eq hp]
  have h := mul_le_mul_of_nonneg_right hs (Real.sqrt_nonneg (t:ℝ))
  rw [mul_self_sqrt hp.le] at h
  linarith only [mul_le_mul_of_nonneg_left h hp.le]

theorem tau_large (C : ℝ) : ∀ᶠ t : ℕ in atTop, C * (t:ℝ) ≤ tau t := by
  filter_upwards [eventually_cast 1, eventually_cast (C^2)] with t ht hc
  rw [tau_eq (by linarith), mul_comm C]
  exact mul_le_mul_of_nonneg_left (le_sqrt_of_sq_le hc) (by positivity)

private theorem loss_bounds (d : ℕ) {t : ℕ} (ht : 256 ≤ (t:ℝ)) :
    -(t:ℝ)^3 ≤ -(t:ℝ)^2 / (32 * ((d:ℝ)+1)) ∧
    -(t:ℝ)^2 / (32 * ((d:ℝ)+1)) ≤ -tau t / (2 * ((d:ℝ)+1)) := by
  have hn : (0:ℝ) ≤ d := by positivity
  have hp : 1 ≤ (t:ℝ) := by linarith
  constructor
  · rw [neg_div, neg_le_neg_iff]
    apply (div_le_self (by positivity) (by linarith : 1 ≤ 32 * ((d:ℝ)+1))).trans
    exact pow_le_pow_right₀ hp (by decide)
  · rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right (tau_small ht) (show 0 ≤ (d:ℝ)+1 by positivity)]

/-- The same integer side works for all requested exponential mesh rates. -/
theorem side_bounds (d : ℕ) (A : ℝ) :
    ∀ᶠ t : ℕ in atTop, exp (9*(t:ℝ)^3) ≤ (side d t : ℝ) ∧
      height t * exp (-(t:ℝ)^2 / (32 * ((d:ℝ)+1))) ≤ (side d t : ℝ) ∧
      (side d t : ℝ) ≤ height t ∧ 0 < (side d t : ℝ) ∧
      (side d t : ℝ) / height t ≤ exp (-A*t) := by
  let a := max A 0
  filter_upwards [eventually_cast 256,
    tau_large ((a+1)*(2*((d:ℝ)+1)))] with t ht hτ
  have ht' : 1 ≤ (t:ℝ) := by linarith
  have hh : 0 < height t := exp_pos _
  let b := -tau t / (2*((d:ℝ)+1))
  let v := height t * exp b
  have vle : v ≤ (side d t:ℝ) := Nat.le_ceil _
  obtain ⟨hl,hr⟩ := loss_bounds d ht
  have low : exp (9*(t:ℝ)^3) ≤ v := by
    unfold v height b
    rw [← Real.exp_add, exp_le_exp]
    linarith only [hl,hr]
  have vp : 1 ≤ v := (one_le_exp (by positivity)).trans low
  have vupper : (side d t:ℝ) ≤ v * exp t := by
    calc
      _ ≤ v + 1 := (Nat.ceil_lt_add_one (zero_le_one.trans vp)).le
      _ ≤ v * 2 := by linarith only [vp]
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (le_trans (by linarith : 2 ≤ (t:ℝ)+1) (add_one_le_exp _)) (zero_le_one.trans vp)
  have ub : (side d t:ℝ) ≤ exp (-a*t) * height t := by
    refine vupper.trans ?_
    unfold v
    rw [mul_comm (exp (-a*t)), mul_assoc, ← Real.exp_add]
    apply mul_le_mul_of_nonneg_left _ hh.le
    rw [exp_le_exp, ← le_sub_iff_add_le]
    unfold b
    rw [div_le_iff₀ (by positivity)]
    linarith only [hτ]
  refine ⟨low.trans vle, (mul_le_mul_of_nonneg_left (exp_le_exp.mpr hr) hh.le).trans vle,
    ub.trans ?_, (exp_pos _).trans_le (low.trans vle), ?_⟩
  · apply mul_le_of_le_one_left hh.le
    exact exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (le_max_right _ _)) (by positivity))
  · exact ((div_le_iff₀ hh).mpr ub).trans (exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (neg_le_neg (le_max_left _ _)) (by positivity)))

/-- The denominator in the support lower bound costs at most an exponential
linear in the parameter, uniformly for every positive number of labels. -/
private theorem denominator (d m t : ℕ) (B : ℝ) (ht : 1 ≤ (t:ℝ)) :
    4 * exp ((B+1)*t) * (m:ℝ)^((10*d+1)*t) ≤
      exp ((4 + |B+1+(10*(d:ℝ)+1)*m|)*t) := by
  calc
    _ ≤ exp 4 * exp ((B+1)*t) * exp (m:ℝ)^((10*d+1)*t) :=
      mul_le_mul (mul_le_mul_of_nonneg_right (le_exp_self _) (exp_pos _).le)
        (pow_le_pow_left₀ (by positivity) (le_exp_self _) _) (by positivity) (by positivity)
    _ ≤ _ := by
      rw [← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add, exp_le_exp]
      push_cast
      have h := mul_le_mul_of_nonneg_right (le_abs_self (B+1+(10*(d:ℝ)+1)*m))
        (show (0:ℝ) ≤ t by positivity)
      linarith only [h, ht]

theorem abundance (d m : ℕ) (B : ℝ) {ε : ℝ} (hm : 1 ≤ m) (he : 0 < ε) :
    ∀ᶠ t : ℕ in atTop, ∀ M : ℝ, height t * exp (-tau t / (2*((d:ℝ)+1))) ≤ M →
      exp (((d:ℝ)-ε)*10*(t:ℝ)^3) ≤ M^d / (4 * exp ((B+1)*t) * (m:ℝ)^((10*d+1)*t)) := by
  let C := 4 + |B+1+(10*(d:ℝ)+1)*m|
  have hc : 0 ≤ C := by unfold C; positivity
  have mp : (0:ℝ) < m := by exact_mod_cast (Nat.succ_le_iff.mp hm)
  filter_upwards [eventually_cast 256, eventually_cast ((C+d)/(10*ε))] with t ht hbig
  intro M hM
  have ht' : 1 ≤ (t:ℝ) := by linarith
  have hlow : exp (10*(t:ℝ)^3 - (t:ℝ)^2) ≤ M := by
    refine le_trans ?_ hM
    unfold height
    rw [← Real.exp_add, exp_le_exp]
    have hd : 0 ≤ (d:ℝ) := by positivity
    have h := div_le_self (sq_nonneg (t:ℝ)) (show 1 ≤ 32*((d:ℝ)+1) by linarith)
    have h' := (loss_bounds d ht).2
    rw [neg_div] at h'
    linarith only [h,h']
  apply (le_div_iff₀ (by positivity)).mpr
  calc
    _ ≤ exp (((d:ℝ)-ε)*10*(t:ℝ)^3) * exp (C*t) :=
      mul_le_mul_of_nonneg_left (denominator d m t B ht') (exp_pos _).le
    _ ≤ exp (10*(t:ℝ)^3 - (t:ℝ)^2)^d := by
      rw [← Real.exp_nat_mul, ← Real.exp_add, exp_le_exp]
      have h₁ := mul_le_mul_of_nonneg_right ((div_le_iff₀ (by positivity)).mp hbig)
        (sq_nonneg (t:ℝ))
      have h₂ := mul_le_mul_of_nonneg_left ht' (show 0 ≤ C*t by positivity)
      linarith only [h₁, h₂]
    _ ≤ _ := pow_le_pow_left₀ (exp_pos _).le hlow _

/-- An upper bound on the mass of each atom and a lower bound on total
mass yield an absolute lower bound for the size of the support. -/
theorem of_mass (d m t : ℕ) (B : ℝ) (hm : 1 ≤ m) (ht : 1 ≤ (t:ℝ))
    {n g e : ℝ} (hg : 0 < g) (hgb : g ≤ exp (B*t)) (he : e ≤ exp (-(B+1)*t))
    (hn : 1/g - e ≤ n * (2*exp (t:ℝ)*(m:ℝ)^((10*d+1)*t)/(side d t:ℝ)^d)) :
    (side d t:ℝ)^d / (4 * exp ((B+1)*t) * (m:ℝ)^((10*d+1)*t)) ≤ n := by
  have mp : (0:ℝ) < m := by exact_mod_cast (Nat.succ_le_iff.mp hm)
  have sp : 0 < (side d t:ℝ) :=
    (show 0 < height t * exp (-tau t / (2*((d:ℝ)+1))) by unfold height; positivity).trans_le
      (Nat.le_ceil _)
  have h₂ : 2 ≤ exp (t:ℝ) := (show 2 ≤ (t:ℝ)+1 by linarith).trans (add_one_le_exp _)
  have hsmall : e ≤ 1 / (2 * exp (B*t)) := by
    refine he.trans ?_
    rw [neg_mul, exp_neg, ← one_div, add_mul, one_mul, Real.exp_add, mul_comm (exp (B*t))]
    exact one_div_le_one_div_of_le (by positivity)
      (mul_le_mul_of_nonneg_right h₂ (exp_pos _).le)
  have hfirst : 1 / (2 * exp (B*t)) ≤ 1/g - e := by
    have a := one_div_le_one_div_of_le hg hgb
    rw [show 1 / (2 * exp (B*t)) = (1 / exp (B*t))/2 by ring] at hsmall ⊢
    linarith only [a, hsmall]
  have h := hfirst.trans hn
  rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)] at h
  rw [div_le_iff₀ (by positivity), add_mul, one_mul, Real.exp_add]
  linarith only [h]

/-- The elementary support estimate at the scale H^(d-ε). -/
theorem support (d m : ℕ) (B : ℝ) {ε : ℝ} (hm : 1 ≤ m) (he : 0 < ε) :
    ∀ᶠ t : ℕ in atTop, ∀ n g e : ℝ, 0 < g → g ≤ exp (B*t) → e ≤ exp (-(B+1)*t) →
      1/g - e ≤ n * (2*exp (t:ℝ)*(m:ℝ)^((10*d+1)*t)/(side d t:ℝ)^d) →
      (height t)^((d:ℝ)-ε) ≤ n := by
  filter_upwards [abundance d m B hm he, eventually_cast 1] with t ha ht
  intro n g e hg hgb heb hn
  rw [height, ← Real.exp_mul, show 10 * (t:ℝ)^3 * ((d:ℝ)-ε) = ((d:ℝ)-ε)*10*(t:ℝ)^3 by ring]
  exact (ha _ (Nat.le_ceil _)).trans (of_mass d m t B hm ht hg hgb heb hn)

/-- Stronger lower bound retaining the subquadratic loss in log H. -/
theorem strong_support (d m : ℕ) (B : ℝ) (hm : 1 ≤ m) :
    ∀ᶠ t : ℕ in atTop, ∀ n g e : ℝ, 0 < g → g ≤ exp (B*t) → e ≤ exp (-(B+1)*t) →
      1/g - e ≤ n * (2*exp (t:ℝ)*(m:ℝ)^((10*d+1)*t)/(side d t:ℝ)^d) →
      height t ^ d * exp (-tau t/2) ≤ n := by
  let C := 4 + |B+1+(10*(d:ℝ)+1)*m|
  filter_upwards [tau_large (2 * ((d:ℝ)+1) * C), eventually_cast 1] with t hτ ht
  intro n g e hg hgb heb hn
  have mp : (0:ℝ) < m := by exact_mod_cast (Nat.succ_le_iff.mp hm)
  refine le_trans ?_ (of_mass d m t B hm ht hg hgb heb hn)
  rw [le_div_iff₀ (by positivity)]
  have hheight : 0 < height t := exp_pos _
  calc
    _ ≤ height t ^ d * exp (-tau t/2) * exp (C*t) :=
      mul_le_mul_of_nonneg_left (denominator d m t B ht) (by positivity)
    _ ≤ (height t * exp (-tau t / (2*((d:ℝ)+1)))) ^ d := by
      rw [mul_pow, mul_assoc, ← Real.exp_nat_mul, ← Real.exp_add]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rw [exp_le_exp, ← mul_div_assoc, le_div_iff₀ (by positivity)]
      linarith only [hτ]
    _ ≤ _ := pow_le_pow_left₀ (by positivity) (Nat.le_ceil _) _

end TileScales

#print axioms TileScales.tests
#print axioms TileScales.tau_eq
#print axioms TileScales.tau_small
#print axioms TileScales.tau_large
#print axioms TileScales.side_bounds
#print axioms TileScales.abundance
#print axioms TileScales.of_mass
#print axioms TileScales.support
#print axioms TileScales.strong_support
