import LabelGrowth

/-! The grouping input of Canonical.Inputs on the paper's scales.
Only the pointwise inverse statement and the atom and arithmetic bounds
are needed. The multiplicity argument does not require a measurable
choice of good approximations. -/
noncomputable section
open NumberField Finset Real UniqueFactorizationMonoid SingularProduct Filter
open scoped Classical
set_option maxHeartbeats 2400000
namespace ArithmeticLocalization.Frequency.Lifts
variable {F : Type} [Field F] [NumberField F] {A : 𝓞 F}
    {d e : MainData.Coeff F} {Q : Ideal (𝓞 F)} {J n : ℕ} {X K : ℝ}

theorem scale_gap (K : ℝ) :
    ∀ᶠ X : ℝ in atTop, ∀ (a : 𝓞 F) (Y : ℝ), 0 < Y →
      X^(7*K+5) ≤ Y^Module.finrank ℚ F → norm a ≤ X^K →
      (2/Y)^Module.finrank ℚ F * norm a * (X^(3*K+2))^2 < TraceSeparation.constant F := by
  let N := Module.finrank ℚ F
  let C := TraceSeparation.constant F
  have hc : 0 < C := TraceSeparation.positive F
  filter_upwards [eventually_gt_atTop ((2:ℝ)^N/C), eventually_gt_atTop 0]
    with X hx hx' a Y hy hs ha
  have he : X^K * (X^(3*K+2))^2 = X^(7*K+4) := by
    rw [← Real.rpow_mul_natCast hx'.le, ← Real.rpow_add hx']
    congr 1
    push_cast
    ring
  have he' : X^(7*K+5) = X * X^(7*K+4) := by
    rw [show 7*K+5 = 1 + (7*K+4) by ring, Real.rpow_add hx', Real.rpow_one]
  have hl := (div_lt_iff₀ hc).mp hx
  rw [div_pow, div_mul_eq_mul_div, div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
  calc
    _ ≤ (2:ℝ)^N * (X^K * (X^(3*K+2))^2) := by rw [← mul_assoc]; gcongr
    _ = (2:ℝ)^N * X^(7*K+4) := by rw [he]
    _ < X * C * X^(7*K+4) := mul_lt_mul_of_pos_right hl (by positivity)
    _ = C * X^(7*K+5) := by rw [he']; ring
    _ ≤ C * Y^N := mul_le_mul_of_nonneg_left hs hc.le

/-- Single pointwise input (30), and the two scales of product-atom
bounds used in the global and local applications of Parseval. -/
structure Pointwise (p : Trial F) (K Δ B X Z : ℝ) : Prop where
  pos : 0 < p.a.Y
  big : X^(7*K+5) ≤ p.a.Y^Module.finrank ℚ F
  shape : p.a = Canonical.full p.e ((log X)^B) p.a.Y
  norms : ∀ a ∈ ({p.e.b,p.e.c} : Finset (𝓞 F)), norm a ≤ X^K
  large : Approx p X Z ((log X)^Δ) (X^(3*K+2))
  y : Trial.Atom p.y ((log X)^Δ * norm p.e.b / p.weight)
  z : Trial.Atom p.z ((log X)^Δ * norm p.e.c / p.weight)
  y' : Trial.Atom p.y ((log X)^Δ * Z / p.weight)
  z' : Trial.Atom p.z ((log X)^Δ * Z / p.weight)

theorem prescribed_omega {ι : Type*} {s : Finset ι} (f : ι → Ideal (𝓞 F))
    (hl : 0 ≤ log (log X)) (hs : s.card ≤ 2*n) (hn : ∀ i ∈ s, f i ≠ ⊥)
    (ho : ∀ i ∈ s, (ProductFibers.omega (f i) : ℝ) ≤ 20 * log (log X)) :
    (ProductFibers.omega (∏ i ∈ s, f i) : ℝ) ≤ 40*n*log (log X) := by
  rw [ProductFibers.omega_prod _ _ hn, Nat.cast_sum]
  refine (sum_le_card_nsmul _ _ _ ho).trans ?_
  rw [nsmul_eq_mul]
  have hc : (s.card : ℝ) ≤ 2*n := by exact_mod_cast hs
  exact (mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ 20*log (log X))).trans_eq (by ring)

theorem from_pointwise (K Δ B : ℝ) (J n : ℕ) :
    ∀ᶠ X : ℝ in atTop, ∀ (p : Trial F) (d : MainData.Coeff F) (Q : Ideal (𝓞 F)),
      Q ≠ ⊥ → principal p.e = principal d * Q → (Euler.support F d).card ≤ J →
      (Ideal.absNorm (principal d) : ℝ) ≤ X^(3*K) →
      (ProductFibers.omega Q : ℝ) ≤ 40*n*log (log X) →
      ∀ Z, 0 < Z → Pointwise p K Δ B X Z → p.Grouped X Δ (exponent J n) B := by
  filter_upwards [scale_gap (F := F) K, groups (F := F) (3*K) J n,
    eventually_gt_atTop 0, tendsto_log_atTop.eventually (eventually_gt_atTop 0)]
    with X hg hcount hx hl p d Q hq he hj hn ho Z hz h
  refine grouped (H := X^(3*K+2)) hl hz ?_ (hcount d p.e Q hq he hj hn ho)
  exact ⟨h.pos, h.shape, by positivity, h.large,
    fun a ha => hg a _ h.pos h.big (h.norms a ha), h.y, h.z, h.y', h.z'⟩

end ArithmeticLocalization.Frequency.Lifts
#print axioms ArithmeticLocalization.Frequency.Lifts.prescribed_omega
#print axioms ArithmeticLocalization.Frequency.Lifts.from_pointwise
