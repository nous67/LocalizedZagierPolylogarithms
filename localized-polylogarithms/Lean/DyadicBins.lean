import PacketDecay

/-!
# Dyadic displacement boxes at the packet scale

Rounding only the displacement coordinates costs at most a factor
two per real dimension, counting complex places twice. The depth of
the boxes is cubic in the sieve parameter. Thus even the full family
of boxes costs at most one exponential factor eventually.
-/
noncomputable section
open NumberField Filter Finset Real
open scoped Classical
namespace DyadicBins

variable (F : Type) [Field F] [NumberField F]

def volume {n : ℕ} (j : InfinitePlace F → Fin (n+1)) : ℝ :=
  ∏ v, ((2:ℝ)^(j v).val)^v.mult

theorem volume_one {n : ℕ} (j : InfinitePlace F → Fin (n+1)) :
    1 ≤ volume F j := by
  calc
    1 = ∏ _v : InfinitePlace F, (1:ℝ) := by simp
    _ ≤ volume F j := prod_le_prod (fun _ _ => zero_le_one)
      (fun _ _ => one_le_pow₀ (one_le_pow₀ (by norm_num)))

theorem volume_zero (n : ℕ) :
    volume F (n := n) (fun _ => 0) = 1 := by
  simp [volume]

private theorem round_up {n : ℕ} {x : ℝ} (hx : x ≤ (2:ℝ)^n) :
    ∃ j : Fin (n+1), x ≤ (2:ℝ)^j.val ∧ (2:ℝ)^j.val ≤ 2 * max 1 x := by
  induction n with
  | zero =>
    refine ⟨0,hx,?_⟩
    simp only [Fin.val_zero,pow_zero]
    linarith only [le_max_left (1:ℝ) x]
  | succ n ih =>
    by_cases h : x ≤ (2:ℝ)^n
    · obtain ⟨j,hj,hj'⟩ := ih h
      exact ⟨j.castSucc,hj,hj'⟩
    · refine ⟨⟨n+1, Nat.lt_succ_self _⟩,hx,?_⟩
      change (2:ℝ)^(n+1) ≤ _
      rw [pow_succ',mul_le_mul_iff_right₀ (by norm_num : (0:ℝ) < 2)]
      exact (le_of_not_ge h).trans (le_max_right _ _)

theorem bin {n : ℕ} (u : InfinitePlace F → ℝ) (h : ∀ v, u v ≤ (2:ℝ)^n) :
    ∃ j : InfinitePlace F → Fin (n+1), (∀ v, u v ≤ (2:ℝ)^(j v).val) ∧
      volume F j ≤ (2:ℝ)^Module.finrank ℚ F * ∏ v, (max 1 (u v))^v.mult := by
  choose j hj hu using fun v => round_up (h v)
  refine ⟨j,hj,?_⟩
  calc
    volume F j ≤ ∏ v, (2 * max 1 (u v))^v.mult :=
      prod_le_prod (fun _ _ => by positivity)
        (fun v _ => pow_le_pow_left₀ (by positivity) (hu v) _)
    _ = _ := by
      simp only [mul_pow,prod_mul_distrib,prod_pow_eq_pow_sum,InfinitePlace.sum_mult_eq]

def depth (d s t : ℕ) := 2 * ((10*s+2)*d*t^3) + 1

theorem cover (d s t : ℕ) :
    2 * (TileScales.height t ^ s)^d * PacketDecay.scale d t ≤
      (2:ℝ)^depth d s t := by
  have he (m : ℕ) : exp (m:ℝ) ≤ (2:ℝ)^(2*m) := by
    rw [pow_mul]
    have hu : exp 1 ≤ (2:ℝ)^2 := by linarith only [Real.exp_one_lt_d9]
    simpa only [← Real.exp_nat_mul,mul_one] using
      pow_le_pow_left₀ (exp_pos _).le hu m
  rw [depth,pow_succ',mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by norm_num : (0:ℝ) ≤ 2)
  unfold TileScales.height PacketDecay.scale
  rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add]
  refine le_trans (le_of_eq ?_) (he _)
  push_cast
  congr 1
  ring

theorem cost (s : ℕ) : ∀ᶠ t : ℕ in atTop,
    (Fintype.card (InfinitePlace F → Fin (depth (Module.finrank ℚ F) s t+1)):ℝ) ≤
      exp t := by
  let d := Module.finrank ℚ F
  let m := Fintype.card (InfinitePlace F)
  let K := 2 * ((10*(s:ℝ)+2)*d) + 2
  have hg := (Real.tendsto_mul_exp_add_div_pow_atTop 1 0 (3*m) zero_lt_one).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [eventually_ge_atTop (1:ℕ), hg.eventually (eventually_ge_atTop (K^m))]
    with t ht hb
  have ht' : 1 ≤ (t:ℝ) := by exact_mod_cast ht
  have hdepth : (depth d s t:ℝ) + 1 ≤ K*(t:ℝ)^3 := by
    unfold depth K
    push_cast
    linarith only [one_le_pow₀ ht' (n := 3)]
  change K^m ≤ (1*exp (t:ℝ)+0) / (t:ℝ)^(3*m) at hb
  rw [one_mul, add_zero, le_div_iff₀ (by positivity)] at hb
  rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Nat.cast_add, Nat.cast_one]
  refine (pow_le_pow_left₀ (by positivity) hdepth m).trans ?_
  rw [mul_pow, ← pow_mul]
  exact hb

end DyadicBins
#print axioms DyadicBins.volume_one
#print axioms DyadicBins.volume_zero
#print axioms DyadicBins.bin
#print axioms DyadicBins.cover
#print axioms DyadicBins.cost
