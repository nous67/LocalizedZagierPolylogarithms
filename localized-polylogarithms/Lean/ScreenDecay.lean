import TileScales

/-!
# Absorbing the losses in character screening

For each fixed requested precision P, use a mesh of exp (−(P+1)t).
The alphabet of tests is at most exponential in t. All losses from
the multiplicative amplification, mesh and deletion are absorbed by
the quadratic exponential before a diagonal choice of precision.
-/

noncomputable section
open Filter Real TileScales
namespace ScreenDecay

private def Slow (x : ℕ → ℝ) : Prop :=
  ∃ C : ℝ, ∀ᶠ t : ℕ in atTop, 0 ≤ x t ∧ x t ≤ exp (C*t)

private theorem large (c : ℝ) : ∀ᶠ t : ℕ in atTop, c ≤ (t:ℝ) :=
  (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_ge_atTop c)

private theorem constant {c : ℝ} (hc : 0 ≤ c) : Slow (fun _ => c) := by
  refine ⟨c, ?_⟩
  filter_upwards [large 1] with t ht
  exact ⟨hc, (le_mul_of_one_le_right hc ht).trans
    ((le_add_of_nonneg_right zero_le_one).trans (add_one_le_exp _))⟩

private theorem variable_bound : Slow (fun t => (t:ℝ)) := by
  refine ⟨1, Eventually.of_forall fun t => ⟨by positivity, ?_⟩⟩
  rw [one_mul]
  exact (le_add_of_nonneg_right zero_le_one).trans (add_one_le_exp _)

private theorem linear (c : ℝ) : Slow (fun t => exp (c*t)) :=
  ⟨c, Eventually.of_forall fun _ => ⟨(exp_pos _).le,le_rfl⟩⟩

private theorem powers (k : ℕ) : Slow (fun t => (2:ℝ)^(k*t)) := by
  refine ⟨k, Eventually.of_forall fun t => ⟨by positivity, ?_⟩⟩
  have h : (2:ℝ) ≤ exp 1 := by linarith only [add_one_le_exp (1:ℝ)]
  have he : exp (↑k * (t:ℝ)) = exp 1 ^ (k*t) := by
    rw [← Real.exp_nat_mul, mul_one, Nat.cast_mul]
  rw [he]
  exact pow_le_pow_left₀ (by norm_num) h _

variable {x y : ℕ → ℝ}

private theorem Slow.mul (hx : Slow x) (hy : Slow y) : Slow (fun t => x t * y t) := by
  obtain ⟨C,hC⟩ := hx
  obtain ⟨D,hD⟩ := hy
  refine ⟨C+D, ?_⟩
  filter_upwards [hC,hD] with t h₁ h₂
  rw [add_mul,Real.exp_add]
  exact ⟨mul_nonneg h₁.1 h₂.1, mul_le_mul h₁.2 h₂.2 h₂.1 (exp_pos _).le⟩

private theorem Slow.pow (hx : Slow x) (n : ℕ) : Slow (fun t => x t ^ n) := by
  obtain ⟨C,hC⟩ := hx
  refine ⟨n*C, ?_⟩
  filter_upwards [hC] with t h
  rw [mul_assoc, Real.exp_nat_mul]
  exact ⟨pow_nonneg h.1 _, pow_le_pow_left₀ h.1 h.2 _⟩

private theorem Slow.succ (hx : Slow x) : Slow (fun t => x t + 1) := by
  obtain ⟨C,hC⟩ := hx
  refine ⟨1 + max C 0, ?_⟩
  filter_upwards [hC, large 1] with t h ht
  have he : 2 ≤ exp t := (show (2:ℝ) ≤ (t:ℝ)+1 by linarith).trans (add_one_le_exp _)
  have hc := h.2.trans (exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (le_max_left C 0) (Nat.cast_nonneg t)))
  have hn : 1 ≤ exp (max C 0 * t) := one_le_exp (by positivity)
  refine ⟨add_nonneg h.1 zero_le_one, ?_⟩
  rw [add_mul, one_mul, Real.exp_add]
  exact (show x t+1 ≤ 2 * exp (max C 0 * t) by linarith only [hc,hn]).trans
    (mul_le_mul_of_nonneg_right he (exp_pos _).le)

private theorem Slow.floor (hx : Slow x) : Slow (fun t => (⌊x t⌋₊:ℝ)) := by
  obtain ⟨C,hC⟩ := hx
  refine ⟨C, ?_⟩
  filter_upwards [hC] with t h
  exact ⟨by positivity, (Nat.floor_le h.1).trans h.2⟩

private theorem Slow.quadratic (hx : Slow x) :
    ∀ᶠ t : ℕ in atTop, x t ≤ exp ((t:ℝ)^2) := by
  obtain ⟨C,hC⟩ := hx
  filter_upwards [hC,large C] with t h ht
  exact h.2.trans (exp_le_exp.mpr (by rw [sq]; exact mul_le_mul_of_nonneg_right ht (by positivity)))

private theorem power_saving {B k t : ℕ} (hk : 2*B < k) (ht : 1 ≤ (t:ℝ)) :
    (height t ^ B)^2 * exp ((t:ℝ)^2) ≤ height t ^ k := by
  have hh : 1 ≤ height t := one_le_exp (by positivity)
  have hq : exp ((t:ℝ)^2) ≤ height t := by
    unfold height
    apply exp_le_exp.mpr
    have h := pow_le_pow_right₀ ht (show 2 ≤ (3:ℕ) by decide)
    linarith only [h, sq_nonneg (t:ℝ)]
  rw [← pow_mul, Nat.mul_comm B 2]
  exact (mul_le_mul_of_nonneg_left hq (by positivity : 0 ≤ height t ^ (2*B))).trans
    (by rw [← pow_succ]; exact pow_le_pow_right₀ hh hk)

theorem bounds (d m B k U : ℕ) (hk : 2*B < k) {A J D P : ℝ}
    (ha : 0 ≤ A) (hd : 1 ≤ D) (hp : 0 ≤ P) :
    ∀ᶠ t : ℕ in atTop,
      let H := height t
      let W := exp ((t:ℝ)^2)
      let K := (10*d+1)*t
      let δ := exp (-(P+1)*t)
      let X := H^B
      let cap := exp (J*t) / H^d
      let V := (D * H^k)^d * (((U:ℝ) * 2^(k*K))^k * cap^k)
      let N := ((⌊1/δ⌋₊ : ℝ)+1)^(2*d)
      let G := 2 * V / δ^(2*k)
      let r := (4*A)^d * exp (J*t) / W
      δ ≤ 1/2 ∧
      (d:ℝ)*X^2 / H^k * V ≤ δ^(2*k) / 2 ∧
      ((m:ℝ)*N) * (G * ((10*B*t+1:ℕ):ℝ)) * r ≤ δ ∧
      2*δ + 2*(d:ℝ)*δ + δ ≤ exp (-P*t) := by
  let V := fun t : ℕ => D^d * (((U:ℝ) * 2^(k*((10*d+1)*t)))^k * exp (J*t)^k)
  let E := fun t : ℕ => exp ((P+1)*t)
  let N := fun t : ℕ => ((⌊E t⌋₊ : ℝ)+1)^(2*d)
  let G := fun t : ℕ => 2 * V t * E t ^ (2*k)
  let R := fun t : ℕ => (4*A)^d * exp (J*t)
  have hV : Slow V := by
    simp only [V, ← Nat.mul_assoc]
    exact ((constant (zero_le_one.trans hd)).pow d).mul
      ((((constant (Nat.cast_nonneg U)).mul (powers (k*(10*d+1)))).pow k).mul
        ((linear J).pow k))
  have hE : Slow E := linear (P+1)
  have hN : Slow N := hE.floor.succ.pow (2*d)
  have hG : Slow G := ((constant (by norm_num : (0:ℝ) ≤ 2)).mul hV).mul (hE.pow (2*k))
  have hR : Slow R := (constant (by positivity : 0 ≤ (4*A)^d)).mul (linear J)
  have hB : Slow (fun t : ℕ => ((10*B*t + 1:ℕ):ℝ)) := by
    simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat] using
      ((constant (by positivity : (0:ℝ) ≤ 10*B)).mul variable_bound).succ
  have hv : Slow (fun t => (d:ℝ) * G t) := (constant (Nat.cast_nonneg d)).mul hG
  have hw := ((((constant (Nat.cast_nonneg (α := ℝ) m)).mul hN).mul (hG.mul hB)).mul hR).mul hE
  filter_upwards [hv.quadratic, hw.quadratic, large 1, large (2+2*d)] with t h₁ h₂ ht hd'
  let H := height t
  have hH : 0 < H := exp_pos _
  have hE' : 0 < E t := exp_pos _
  have hveq : (D * H^k)^d * (((U:ℝ)*2^(k*((10*d+1)*t)))^k * (exp (J*t) / H^d)^k) = V t := by
    unfold V
    rw [mul_pow D, ← pow_mul, Nat.mul_comm k d, pow_mul, div_pow]
    field_simp
  have hδ : exp (-(P+1)*(t:ℝ)) = (E t)⁻¹ := by rw [neg_mul, Real.exp_neg]
  have hfinal : 2*exp (-(P+1)*(t:ℝ)) + 2*(d:ℝ)*exp (-(P+1)*(t:ℝ)) +
      exp (-(P+1)*(t:ℝ)) ≤ exp (-P*t) := by
    have hc := (show (2+2*(d:ℝ))+1 ≤ (t:ℝ)+1 by linarith only [hd']).trans (add_one_le_exp _)
    calc
      _ = (2+2*(d:ℝ)+1) * exp (-(P+1)*(t:ℝ)) := by ring
      _ ≤ exp t * exp (-(P+1)*(t:ℝ)) := mul_le_mul_of_nonneg_right hc (exp_pos _).le
      _ = _ := by rw [← Real.exp_add]; congr 1; ring
  refine ⟨?_,?_,?_,hfinal⟩
  · have he : 2 ≤ E t := (show (2:ℝ) ≤ (t:ℝ)+1 by linarith only [ht]).trans
      ((add_one_le_exp _).trans (exp_le_exp.mpr
        (le_mul_of_one_le_left (by positivity) (by linarith only [hp]))))
    rw [hδ, ← one_div]
    exact one_div_le_one_div_of_le (by norm_num) he
  · rw [hveq,hδ,inv_pow,div_mul_eq_mul_div]
    have hpos : 0 < E t ^ (2*k) := by positivity
    rw [div_le_div_iff₀ (by positivity) (by norm_num), ← div_eq_inv_mul, le_div_iff₀ hpos]
    calc
      _ = (height t ^ B)^2 * ((d:ℝ) * G t) := by unfold G; ring
      _ ≤ (height t ^ B)^2 * exp ((t:ℝ)^2) :=
        mul_le_mul_of_nonneg_left h₁ (by positivity)
      _ ≤ _ := power_saving hk ht
  · rw [hveq,hδ,inv_pow,div_inv_eq_mul,div_inv_eq_mul,one_mul,← mul_div_assoc,
        ← one_div, div_le_div_iff₀ (exp_pos _) hE', one_mul]
    exact h₂

end ScreenDecay
#print axioms ScreenDecay.bounds
