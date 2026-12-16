import KroneckerSummable
import Mathlib.NumberTheory.LSeries.MellinEqDirichlet

/-! The Mellin transform used to define the continuation agrees at
positive integer weights with the series of the normalized quadratic
form. The index zero has contribution zero in the Dirichlet series. -/
noncomputable section
open Filter Real Asymptotics Topology MeasureTheory Set
namespace HigherKronecker.Analytic.Binary
set_option maxHeartbeats 1600000

variable {b : ℝ} {n : ℕ}

def epstein (b u : ℝ) (n : ℕ) := ∑' l : Lattice, 1 / form b u l ^ n

def series (b u w D : ℝ) (n : ℕ) : ℝ :=
  (∑' l : Lattice, 1 / ((√D/2) * form b u l)^n) / w

theorem theta_sum (hb : 0 < b) (u : ℝ) (t : ℝ) (ht : t ∈ Ioi (0:ℝ)) :
    HasSum (fun l : Lattice => if form b u l = 0 then 0 else
      (1:ℂ) * exp (-π * form b u l * t)) (theta b u t - 1) := by
  have h := summable_term hb u ht
  let f := fun l => if l = 0 then 0 else term b u t l
  have hf : Summable f := by
    apply h.norm.of_norm_bounded
    intro l
    unfold f
    split <;> simp
  have e : theta b u t - 1 = ∑' l, f l := by
    rw [theta,h.tsum_eq_add_tsum_ite 0,show term b u t 0 = 1 by simp [term,form],add_sub_cancel_left]
  rw [e]
  convert hf.hasSum using 1
  funext l
  simp only [f,term,form_zero hb,one_mul,mul_right_comm (-π) (form b u l) t]

theorem mellin_epstein (hb : 0 < b) (u : ℝ) (hn : 2 ≤ n) :
    (datum hb u).pair.Λ n =
      ((π:ℂ)^n)⁻¹ * Complex.Gamma n * (epstein b u n : ℂ) := by
  have hs : 1 < (n:ℂ).re := by
    rw [Complex.natCast_re]
    exact_mod_cast (show 1 < n by omega)
  have h := hasSum_mellin_pi_mul₀ (p := form b u) (a := fun _ => 1)
    (F := fun t => theta b u t - 1) (form_nonneg hb u) (zero_lt_one.trans hs)
    (theta_sum hb u) (by
      simpa only [norm_one,Complex.natCast_re,rpow_natCast] using summable_weights hb u hn)
  have he := ((datum hb u).mellin_value n hs).2
  change mellin (fun t => theta b u t - 1) (n:ℂ) = _ at he
  rw [← he,← h.tsum_eq,epstein,Complex.ofReal_tsum,← tsum_mul_left]
  apply tsum_congr
  intro l
  simp only [Complex.cpow_neg,Complex.cpow_natCast,Complex.ofReal_div,Complex.ofReal_one,
    Complex.ofReal_pow,mul_one,mul_one_div]

theorem series_eq (b u w D : ℝ) (n : ℕ) :
    series b u w D n = ((√D/2)^n)⁻¹ * epstein b u n / w := by
  rw [series,epstein,← tsum_mul_left]
  congr 1
  apply tsum_congr
  intro l
  rw [mul_pow,one_div,mul_inv,one_div]

theorem zeta_series (hb : 0 < b) (u w D : ℝ) (hn : 2 ≤ n) :
    (datum hb u).zeta w D n = (series b u w D n : ℂ) := by
  have hg : Complex.Gamma n ≠ 0 := by
    obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
    rw [Nat.cast_succ,Complex.Gamma_nat_eq_factorial]
    exact_mod_cast m.factorial_ne_zero
  rw [Theta.zeta,uncomplete,Theta.completed,mellin_epstein hb u hn,Complex.cpow_neg,
    Complex.cpow_natCast,series_eq]
  have he : π * Theta.scale D = √D/2 := by
    unfold Theta.scale
    field_simp
  rw [← he]
  push_cast
  rw [mul_pow,mul_inv]
  calc
    _ = ((π:ℂ)^n)⁻¹ * ((Theta.scale D:ℂ)^n)⁻¹ * (epstein b u n : ℂ) / w *
        (Complex.Gamma n * (Complex.Gamma n)⁻¹) := by ring
    _ = _ := by rw [mul_inv_cancel₀ hg,mul_one]

end HigherKronecker.Analytic.Binary
#print axioms HigherKronecker.Analytic.Binary.mellin_epstein
#print axioms HigherKronecker.Analytic.Binary.zeta_series
