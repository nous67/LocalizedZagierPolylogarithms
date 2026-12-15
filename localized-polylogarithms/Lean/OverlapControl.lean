import Mathlib

/-!
# Overlap estimates for a dyadic range of assigned arcs

Take T = H^(d/5). Then T^(5*(r-i)) is the d-th power of the free scale
at a group having i prescribed factors. The dyadic height x is at most
C*T^(5*s+1), including the constant C from rounding up. D and E are
the gcd norms in the two groups treated by Cauchy–Schwarz. Z is the
dyadic height divided by the product of all three gcd norms.
-/

open MeasureTheory
namespace OverlapControl

noncomputable def overlap (T x Z D : ℝ) (r i : ℕ) : ℝ :=
  x * Z / (D * T ^ (5 * (r - i)))

/-- The gain on each term uses nine units in the exponent of T.
There is no assumption that the overlap factor itself is small. -/
theorem ratio {s r i j : ℕ} {T C x Z D : ℝ}
    (hT : 1 ≤ T) (hC : 0 ≤ C) (hZ : 0 < Z) (hD : 1 ≤ D)
    (height : x ≤ C * T ^ (5*s + 1)) (budget : s+i+j+2 ≤ r) :
    overlap T x Z D r i * T ^ (5*j) / Z ≤ C / T ^ 9 := by
  have ht : 0 < T := zero_lt_one.trans_le hT
  have hd : 0 < D := zero_lt_one.trans_le hD
  have he : 5*s+1+5*j+9 ≤ 5*(r-i) := by omega
  calc
    _ = x * T ^ (5*j) / (D * T ^ (5*(r-i))) := by
      unfold overlap
      field_simp
    _ ≤ _ := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      calc
        _ ≤ C * T ^ (5*s+1) * T ^ (5*j) * T ^ 9 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right height
            (by positivity)) (by positivity)
        _ = C * T ^ (5*s+1+5*j+9) := by rw [pow_add, pow_add]; ring
        _ ≤ C * T ^ (5*(r-i)) :=
          mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hT he) hC
        _ ≤ C * (D * T ^ (5*(r-i))) :=
          mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (by positivity) hD) hC

/-- Both error terms of the packet estimate. v is the normalized energy
of the k group, bounded using the global Parseval estimate. -/
theorem errors {g h k r : ℕ} {T C x Z D E v : ℝ}
    (hT : 1 ≤ T) (hC : 0 ≤ C) (hZ : 0 < Z) (hx : 0 ≤ x)
    (hD : 1 ≤ D) (hE : 1 ≤ E)
    (height : x ≤ C * T ^ (5*(g+h+k)+1))
    (budget : 2*(g+h+k)-g+2 ≤ r) (globalK : v ≤ T ^ (5*k) / E) :
    overlap T x Z D r h * v / Z ≤ C / T ^ 9 ∧
    overlap T x Z E r k / Z ≤ C / T ^ 9 := by
  have ht : 0 < T := zero_lt_one.trans_le hT
  have hd : 0 < D := zero_lt_one.trans_le hD
  have hv := globalK.trans (div_le_self (by positivity) hE)
  have hm : 0 ≤ overlap T x Z D r h := by unfold overlap; positivity
  constructor
  · exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hv hm) hZ.le).trans
      (ratio hT hC hZ hD height (by omega))
  · simpa only [mul_zero, pow_zero, mul_one] using
      (ratio (r := r) (i := k) (j := 0) hT hC hZ hE height (by omega))

/-- Combining the local and global bounds first avoids the product
of the two packet overlap factors. -/
theorem energy {g h k r : ℕ} {T C x Z D E u v : ℝ}
    (hT : 1 ≤ T) (hC : 0 ≤ C) (hZ : 0 < Z) (hx : 0 ≤ x)
    (hD : 1 ≤ D) (hE : 1 ≤ E)
    (height : x ≤ C * T ^ (5*(g+h+k)+1))
    (budget : 2*(g+h+k)-g+2 ≤ r)
    (hv : 0 ≤ v)
    (localH : u ≤ 1 + overlap T x Z D r h)
    (localK : v ≤ 1 + overlap T x Z E r k)
    (globalK : v ≤ T ^ (5*k) / E) :
    u * v / Z ≤ 1 / Z + 2 * C / T ^ 9 := by
  obtain ⟨eh, ek⟩ := errors (g := g) (h := h) hT hC hZ hx hD hE height budget globalK
  calc
    _ ≤ (1 + overlap T x Z D r h) * v / Z :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right localH hv) hZ.le
    _ = v / Z + overlap T x Z D r h * v / Z := by rw [add_mul, one_mul, add_div]
    _ ≤ (1 + overlap T x Z E r k) / Z + C / T ^ 9 :=
      add_le_add (div_le_div_of_nonneg_right localK hZ.le) eh
    _ ≤ (1 / Z + C / T ^ 9) + C / T ^ 9 := by
      rw [add_div]
      exact add_le_add_right (add_le_add_left ek _) _
    _ = _ := by ring

/-- A complete estimate on a dyadic range. The measure may incorporate
the common factor Y^d. A is the pointwise loss from (A); B bounds the
local and global squared-energy losses after the gcd factors are removed.
The conclusion places the absolute value *inside* the integral. -/
theorem absolute_arc {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f₁ f₂ f₃ : Ω → ℂ}
    {g h k r : ℕ} {T C x Z D E A B : ℝ}
    (hT : 1 ≤ T) (hC : 0 ≤ C) (hZ : 0 < Z) (hx : 0 ≤ x)
    (hD : 1 ≤ D) (hE : 1 ≤ E)
    (height : x ≤ C * T ^ (5*(g+h+k)+1))
    (budget : 2*(g+h+k)-g+2 ≤ r)
    (hA : 0 ≤ A) (hB : 0 < B)
    (mem₂ : MemLp f₂ 2 μ) (mem₃ : MemLp f₃ 2 μ)
    (pointwise : ∀ᵐ y ∂μ, ‖f₁ y‖ ^ 2 ≤ A / (D * E * Z))
    (localH : (∫ y, ‖f₂ y‖ ^ 2 ∂μ) ≤ B * D * (1 + overlap T x Z D r h))
    (localK : (∫ y, ‖f₃ y‖ ^ 2 ∂μ) ≤ B * E * (1 + overlap T x Z E r k))
    (globalK : (∫ y, ‖f₃ y‖ ^ 2 ∂μ) ≤ B * T ^ (5*k)) :
    (∫ y, ‖f₁ y * f₂ y * f₃ y‖ ∂μ) ^ 2 ≤
      A * B ^ 2 * (1 / Z + 2 * C / T ^ 9) := by
  let J := ∫ y, ‖f₂ y‖ ^ 2 ∂μ
  let W := ∫ y, ‖f₃ y‖ ^ 2 ∂μ
  let U := A / (D * E * Z)
  have hd : 0 < D := zero_lt_one.trans_le hD
  have he : 0 < E := zero_lt_one.trans_le hE
  have hu : 0 ≤ U := by unfold U; positivity
  have hj : 0 ≤ J := integral_nonneg (fun y => sq_nonneg _)
  have hw : 0 ≤ W := integral_nonneg (fun y => sq_nonneg _)
  have estimate :
      (J / (B * D)) * (W / (B * E)) / Z ≤ 1 / Z + 2 * C / T ^ 9 := by
    apply energy (g := g) (h := h) (k := k) (r := r) hT hC hZ hx hD hE height budget
    · positivity
    · rw [div_le_iff₀ (by positivity), mul_comm]
      exact localH
    · rw [div_le_iff₀ (by positivity), mul_comm]
      exact localK
    · rw [div_le_div_iff₀ (by positivity) he]
      calc
        _ ≤ B * T ^ (5*k) * E := mul_le_mul_of_nonneg_right globalK he.le
        _ = _ := by ring
  have h₂ : MemLp f₂ (ENNReal.ofReal 2) μ := by simpa using mem₂
  have h₃ : MemLp f₃ (ENNReal.ofReal 2) μ := by simpa using mem₃
  have cs : (∫ y, ‖f₂ y‖ * ‖f₃ y‖ ∂μ) ≤ Real.sqrt J * Real.sqrt W := by
    simpa only [J, W, Real.rpow_two, Real.sqrt_eq_rpow] using
      integral_mul_norm_le_Lp_mul_Lq Real.HolderConjugate.two_two h₂ h₃
  have ab : (∫ y, ‖f₁ y * f₂ y * f₃ y‖ ∂μ) ≤
      Real.sqrt U * (Real.sqrt J * Real.sqrt W) := by
    calc
      _ ≤ ∫ y, Real.sqrt U * (‖f₂ y‖ * ‖f₃ y‖) ∂μ := by
        apply integral_mono_of_nonneg (Filter.Eventually.of_forall fun y => norm_nonneg _)
          ((mem₂.norm.integrable_mul mem₃.norm).const_mul _)
        filter_upwards [pointwise] with y hy
        rw [norm_mul, norm_mul, mul_assoc]
        exact mul_le_mul_of_nonneg_right (Real.le_sqrt_of_sq_le hy) (by positivity)
      _ ≤ _ := by
        rw [integral_const_mul]
        exact mul_le_mul_of_nonneg_left cs (by positivity)
  calc
    _ ≤ (Real.sqrt U * (Real.sqrt J * Real.sqrt W)) ^ 2 :=
      pow_le_pow_left₀ (integral_nonneg (fun _ => norm_nonneg _)) ab _
    _ = U * (J * W) := by rw [mul_pow, mul_pow, Real.sq_sqrt hu,
      Real.sq_sqrt hj, Real.sq_sqrt hw]
    _ = A * B ^ 2 * ((J / (B * D)) * (W / (B * E)) / Z) := by
      unfold U
      field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left estimate (by positivity)

end OverlapControl

#print axioms OverlapControl.ratio
#print axioms OverlapControl.errors
#print axioms OverlapControl.energy
#print axioms OverlapControl.absolute_arc

