import GaussianCharacter

/-!
# Odd values of the conductor-four Dirichlet L-series

The sine series at a quarter period has the required coefficients.
Its odd values are rational multiples of powers of π, with rational
factor given by evaluation of a Bernoulli polynomial at 1/4.
-/
noncomputable section
namespace ZagierGaussian
set_option maxHeartbeats 1600000

theorem character_sin (n : ℕ) :
    Real.sin (2 * Real.pi * (1 / 4) * n) = (ZMod.χ₄ n : ℝ) := by
  rw [← character_im,← Complex.exp_ofReal_mul_I_im]
  have he : ((2 * Real.pi * (1 / 4) * n : ℝ) : ℂ) * Complex.I =
      n * ((Real.pi : ℂ) / 2 * Complex.I) := by
    push_cast
    ring
  rw [he,Complex.exp_nat_mul,Complex.exp_pi_div_two_mul_I]

theorem character_sinZeta {s : ℂ} (hs : 1 < s.re) :
    LSeries (fun n : ℕ => (ZMod.χ₄ n : ℂ)) s = HurwitzZeta.sinZeta (1/4 : ℝ) s := by
  simpa only [character_sin,Complex.ofReal_intCast] using
    (HurwitzZeta.LSeriesHasSum_sin (1/4 : ℝ) hs).LSeries_eq

def betaScale (k : ℕ) : ℚ :=
  (-1)^(k+1) * 2^(2*k+1) / 2 / (Nat.factorial (2*k+1) : ℚ) *
    (Polynomial.bernoulli (2*k+1)).eval (1/4)

theorem character_odd_formula (k : ℕ) (hk : k ≠ 0) :
    LSeries (fun n : ℕ => (ZMod.χ₄ n : ℂ)) ((2*k+1 : ℕ) : ℂ) =
      (betaScale k : ℂ) * Real.pi ^ (2*k+1) := by
  have hs : 1 < ((2*k+1 : ℕ) : ℂ).re := by
    norm_cast
    omega
  rw [character_sinZeta hs,Nat.cast_add,Nat.cast_mul,Nat.cast_one,Nat.cast_ofNat,
    HurwitzZeta.sinZeta_two_mul_nat_add_one hk
      (show (1/4:ℝ) ∈ Set.Icc 0 1 by norm_num)]
  have he : ((1/4 : ℝ) : ℂ) = algebraMap ℚ ℂ (1/4 : ℚ) := by simp
  rw [he,Polynomial.eval_map,Polynomial.eval₂_at_apply,betaScale,mul_pow,
    show ∀ q : ℚ, (algebraMap ℚ ℂ) q = (q : ℂ) from fun _ => rfl]
  push_cast
  ring

theorem character_odd (m : ℕ) (hm : 2 ≤ m) (ho : Odd m) :
    ∃ q : ℚ, q ≠ 0 ∧ LSeries (fun n : ℕ => (ZMod.χ₄ n : ℂ)) m =
      (q : ℂ) * Real.pi ^ m := by
  have hn : LSeries (fun n : ℕ => (ZMod.χ₄ n : ℂ)) m ≠ 0 :=
    DirichletCharacter.LSeries_ne_zero_of_one_lt_re
      (ZMod.χ₄.ringHomComp (Int.castRingHom ℂ)) (s:=m) (by norm_cast)
  obtain ⟨k,rfl⟩ := ho
  have he := character_odd_formula k (by omega)
  refine ⟨betaScale k,fun h => hn ?_,he⟩
  rw [he,h,Rat.cast_zero,zero_mul]

theorem character_three :
    LSeries (fun n : ℕ => (ZMod.χ₄ n : ℂ)) 3 = (Real.pi : ℂ)^3 / 32 := by
  have h := character_odd_formula 1 one_ne_zero
  have he : betaScale 1 = 1 / 32 := by
    rw [betaScale,show 2*1+1=3 by decide,Polynomial.bernoulli_three_eval_one_quarter]
    norm_num [Nat.factorial]
  rw [he] at h
  rw [show 2*1+1=3 by decide,show ((3:ℕ) : ℂ) = 3 by norm_num] at h
  rw [h]
  push_cast
  ring

end ZagierGaussian
#print axioms ZagierGaussian.character_sinZeta
#print axioms ZagierGaussian.character_odd_formula
#print axioms ZagierGaussian.character_odd
#print axioms ZagierGaussian.character_three
