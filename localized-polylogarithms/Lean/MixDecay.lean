import TileScales

/-!
# Simultaneous scale choices for the one-variable mixing bound

The growth of the residue mass cap is independent of the mesh. We first
bound that cap, then choose the mesh to control the variation in a single
free label, and finally choose a character precision for that mesh.
-/
noncomputable section
open Filter Real TileScales
namespace MixDecay

private theorem scalar {c t : ℝ} (hc : 0 ≤ c) (ht : 1 ≤ t) : c ≤ exp (c*t) :=
  (le_mul_of_one_le_right hc ht).trans
    ((le_add_of_nonneg_right zero_le_one).trans (add_one_le_exp _))

private theorem two (n t : ℕ) : (2:ℝ) ^ (n*t) ≤ exp ((n:ℝ)*t) := by
  have h : (2:ℝ) ≤ exp 1 := by linarith only [add_one_le_exp (1:ℝ)]
  have he : exp (↑n * (t:ℝ)) = exp 1 ^ (n*t) := by
    rw [← Real.exp_nat_mul, mul_one, Nat.cast_mul]
  rw [he]
  exact pow_le_pow_left₀ (by norm_num) h _

private theorem mesh (d : ℕ) {R M t : ℝ} (hr : 0 ≤ R) (hm : 0 ≤ M) (ht : 1 ≤ t) :
    ((⌊2*R/exp (-M*t)⌋₊:ℝ)+1)^d ≤ exp ((d:ℝ)*(2*R+1+M)*t) := by
  rw [neg_mul,Real.exp_neg,div_inv_eq_mul,mul_assoc (d:ℝ), Real.exp_nat_mul]
  apply pow_le_pow_left₀ (by positivity)
  rw [add_mul (2*R+1), Real.exp_add]
  have hu : 1 ≤ exp (M*t) := one_le_exp (mul_nonneg hm (zero_le_one.trans ht))
  calc
    _ ≤ 2*R*exp (M*t) + 1 := add_le_add (Nat.floor_le (by positivity)) le_rfl
    _ ≤ (2*R+1)*exp (M*t) := by rw [add_mul,one_mul]; exact add_le_add le_rfl hu
    _ ≤ _ := mul_le_mul_of_nonneg_right (scalar (by positivity) ht) (exp_pos _).le

private def cost (d k U : ℕ) (E : ℝ) :=
    (U:ℝ) + ((k*(10*d+1):ℕ):ℝ) + (2+|E|)

private theorem loss (d k U t : ℕ) {E : ℝ} (ht : 1 ≤ (t:ℝ)) :
    ((U:ℝ)*2^(k*((10*d+1)*t))) * (2*exp (E*t)) ≤ exp (cost d k U E * t) := by
  unfold cost
  rw [← Nat.mul_assoc k, add_mul, Real.exp_add, add_mul, Real.exp_add,
    add_mul 2, Real.exp_add]
  refine mul_le_mul
    (mul_le_mul (scalar (Nat.cast_nonneg U) ht) (two _ _) (by positivity) (exp_pos _).le)
    (mul_le_mul (scalar (by norm_num) ht) ?_ (exp_pos _).le (exp_pos _).le)
    (by positivity) (by positivity)
  exact exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity))

private theorem volume (d k : ℕ) {A H b t n : ℝ} (ha : 0 ≤ A) (hh : 0 < H)
    (hb : 0 ≤ b) (ht : 1 ≤ t) (hn : n ≤ exp (b*t) * H^(d*k)) :
    max n ((4*(A*H)^k)^d) ≤ exp (((4*A^k)^d+b)*t) * H^(d*k) := by
  have hp := zero_le_one.trans ht
  apply max_le
  · exact hn.trans (mul_le_mul_of_nonneg_right (exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) hp)) (by positivity))
  · have h : (4*(A*H)^k)^d = (4*A^k)^d * H^(d*k) := by
      rw [mul_pow A,mul_assoc 4 (A^k) (H^k) |>.symm,mul_pow,← pow_mul H, Nat.mul_comm]
    rw [h]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact (scalar (by positivity) ht).trans (exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hb) hp))

theorem bounds (d k U : ℕ) {A R E P b : ℝ}
    (ha : 0 ≤ A) (hr : 0 ≤ R) (hp : 0 ≤ P) (hb : 0 ≤ b) :
    ∃ M J N : ℝ, 0 ≤ M ∧ 0 ≤ J ∧ 0 ≤ N ∧ ∀ᶠ t : ℕ in atTop,
      let H := height t
      let K := (10*d+1)*t
      let η := exp (-M*t)
      let B := exp (J*t)
      let δ := exp (-N*t)
      (∀ n : ℝ, n ≤ exp (b*t) * H^(d*k) →
        max n ((4*(A*H)^k)^d) * ((((U:ℝ) * 2^(k*K))^k) * (2*(exp (E*t)/H^d))^k) ≤ B^2) ∧
      ((⌊2*R/η⌋₊:ℝ)+1)^d * (δ*B) + exp (b*t)*η*B ≤ exp (-P*t) := by
  let J := ((4*A^k)^d+b) + (k:ℝ) * cost d k U E
  let M := b+J+P+1
  let N := (d:ℝ)*(2*R+1+M)+J+P+1
  have hj : 0 ≤ J := by unfold J cost; positivity
  have hm : 0 ≤ M := by unfold M; positivity
  have hn : 0 ≤ N := by unfold N; positivity
  refine ⟨M,J,N,hm,hj,hn,?_⟩
  filter_upwards [eventually_ge_atTop (1:ℕ)] with t ht
  have ht' : 1 ≤ (t:ℝ) := by exact_mod_cast ht
  let H := height t
  have hh : 0 < H := exp_pos _
  constructor
  · intro n h
    let a := ((U:ℝ) * 2^(k*((10*d+1)*t)))
    have he : a^k * (2*(exp (E*t)/H^d))^k = (a*(2*exp (E*t)))^k / H^(d*k) := by
      rw [← mul_div_assoc, div_pow, ← mul_div_assoc, ← mul_pow, pow_mul H]
    have hq : (a*(2*exp (E*t)))^k ≤ exp ((k:ℝ) * cost d k U E * t) := by
      rw [mul_assoc (k:ℝ), Real.exp_nat_mul]
      exact pow_le_pow_left₀ (by positivity) (loss d k U t ht') _
    rw [he]
    calc
      _ ≤ (exp (((4*A^k)^d+b)*t) * H^(d*k)) *
          (exp ((k:ℝ)*cost d k U E*t) / H^(d*k)) :=
        mul_le_mul (volume d k ha hh hb ht' h) (div_le_div_of_nonneg_right hq (by positivity))
          (by unfold a; positivity) (by positivity)
      _ = exp (J*t) := by
        rw [mul_assoc, mul_div_cancel₀ _ (by positivity), ← Real.exp_add, ← add_mul]
      _ ≤ _ := le_self_pow₀ (one_le_exp (by positivity)) (by decide)
  · have h₁ : ((⌊2*R/exp (-M*t)⌋₊:ℝ)+1)^d * (exp (-N*t)*exp (J*t)) ≤
        exp (-(P+1)*t) := by
      refine (mul_le_mul_of_nonneg_right (mesh d hr hm ht') (by positivity)).trans_eq ?_
      rw [← Real.exp_add, ← Real.exp_add]
      unfold N
      congr 1
      ring
    have h₂ : exp (b*t)*exp (-M*t)*exp (J*t) = exp (-(P+1)*t) := by
      rw [← Real.exp_add, ← Real.exp_add]
      unfold M
      congr 1
      ring
    refine (add_le_add h₁ h₂.le).trans ?_
    have ht₂ : 2 ≤ exp t :=
      (show (2:ℝ) ≤ (t:ℝ)+1 by linarith only [ht']).trans (add_one_le_exp _)
    rw [← two_mul]
    refine (mul_le_mul_of_nonneg_right ht₂ (exp_pos _).le).trans_eq ?_
    rw [← Real.exp_add]
    congr 1
    ring

end MixDecay
#print axioms MixDecay.bounds
