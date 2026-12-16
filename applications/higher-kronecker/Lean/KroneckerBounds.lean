import KroneckerTheta

/-! Determinant-one binary forms. Index a lattice point by (y,x)
so that the inner summation runs over x. -/
noncomputable section
open Filter Real Asymptotics Topology MeasureTheory Set
namespace HigherKronecker.Analytic.Binary
set_option maxHeartbeats 1600000

abbrev Lattice := ℤ × ℤ

def normSq (l : Lattice) : ℝ := (l.2:ℝ)^2 + (l.1:ℝ)^2

def form (b u : ℝ) (l : Lattice) : ℝ :=
  ((l.2:ℝ) + u*l.1)^2 / b + b * (l.1:ℝ)^2

def term (b u t : ℝ) (l : Lattice) : ℂ :=
  (Real.exp (-π * t * form b u l) : ℂ)

def theta (b u t : ℝ) := ∑' l : Lattice, term b u t l

theorem gap (l : Lattice) (h : l ≠ 0) : 1 ≤ normSq l := by
  have h' : 1 ≤ l.2^2 + l.1^2 := by
    have e : l.2^2 + l.1^2 ≠ 0 := by
      intro hz
      have h₁ : l.1^2 = 0 := by nlinarith [sq_nonneg l.2]
      have h₂ : l.2^2 = 0 := by nlinarith [sq_nonneg l.1]
      exact h (Prod.ext (sq_eq_zero_iff.mp h₁) (sq_eq_zero_iff.mp h₂))
    have hp := add_nonneg (sq_nonneg l.2) (sq_nonneg l.1)
    omega
  unfold normSq
  exact_mod_cast h'

theorem coercive {b : ℝ} (hb : 0 < b) (u : ℝ) :
    ∃ c : ℝ, 0 < c ∧ ∀ l, c * normSq l ≤ π * form b u l := by
  let K := 2*b + (2*u^2+1)/b
  have hk : 0 < K := by unfold K; positivity
  refine ⟨π/K,by positivity,fun l => ?_⟩
  rw [div_mul_eq_mul_div,div_le_iff₀ hk,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ pi_pos.le
  let y : ℝ := l.1
  let x : ℝ := l.2
  calc
    normSq l ≤ 2*(x+u*y)^2 + (2*u^2+1)*y^2 := by
      change x^2 + y^2 ≤ _
      nlinarith [sq_nonneg (x+2*u*y)]
    _ = ((x+u*y)^2/b)*(2*b) + (b*y^2)*((2*u^2+1)/b) := by field_simp
    _ ≤ form b u l * K := by
      change _ ≤ ((x+u*y)^2/b + b*y^2) * (2*b + (2*u^2+1)/b)
      rw [add_mul,mul_add,mul_add]
      linarith [show 0 ≤ ((x+u*y)^2/b)*((2*u^2+1)/b) by positivity,
        show 0 ≤ b*y^2*(2*b) by positivity]

theorem summable_gaussian {a : ℝ} (ha : 0 < a) :
    Summable fun n : ℤ => exp (-a * (n:ℝ)^2) := by
  have hh : Summable fun n : ℕ => exp (-a * (n:ℝ)^2) := by
    apply Summable.of_nonneg_of_le (fun n => (exp_pos _).le) _
      (summable_geometric_of_lt_one (exp_pos (-a)).le (exp_lt_one_iff.mpr (neg_lt_zero.mpr ha)))
    intro n
    rw [← exp_nat_mul,exp_le_exp,mul_comm (n:ℝ)]
    apply mul_le_mul_of_nonpos_left _ (neg_nonpos.mpr ha.le)
    exact_mod_cast (show n ≤ n^2 by nlinarith)
  rw [summable_int_iff_summable_nat_and_neg]
  constructor <;> simpa using hh

theorem summable_majorant {a : ℝ} (ha : 0 < a) :
    Summable fun l : Lattice => exp (-a * normSq l) := by
  have h := (summable_gaussian ha).mul_of_nonneg (summable_gaussian ha)
    (fun _ => (exp_pos _).le) (fun _ => (exp_pos _).le)
  simpa only [normSq,mul_add,exp_add,mul_comm] using h

theorem norm_term (b u t : ℝ) (l : Lattice) :
    ‖term b u t l‖ = exp (-π*t*form b u l) := by
  rw [term,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (exp_pos _)]

end HigherKronecker.Analytic.Binary
#print axioms HigherKronecker.Analytic.Binary.gap
#print axioms HigherKronecker.Analytic.Binary.coercive
#print axioms HigherKronecker.Analytic.Binary.summable_majorant
