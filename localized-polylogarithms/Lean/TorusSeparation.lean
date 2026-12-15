import TorusExact
import TileScales
import CenterIntegral

/-!
# Separation of centers at small additive conductors

A common integral annihilator of two points annihilates their difference.
Some coordinate of a nonzero difference has positive norm, bounded below
by the reciprocal of the annihilator. On boxes at the scale of the small
arcs this rules out distinct centers and distinct real displacements.
-/
noncomputable section
open NumberField WeightFive.FourierCount TorusExact Real Filter

namespace TorusSeparation

variable {J : Type*} [Fintype J]

theorem torsion_gap {n : ℕ} (hn : 0 < n) {τ : UnitAddTorus J}
    (hτ : n • τ = 0) (hne : τ ≠ 0) : 1 ≤ (n:ℝ)*‖τ‖ := by
  obtain ⟨i,hi⟩ : ∃ i, τ i ≠ 0 := by
    by_contra! h
    exact hne (funext h)
  have he : n • τ i = 0 := congrFun hτ i
  have ht := isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨n,hn,he⟩
  have hl := AddCircle.le_add_order_smul_norm_of_isOfFinAddOrder ht hi
  rw [nsmul_eq_mul] at hl
  have hd : addOrderOf (τ i) ≤ n := Nat.le_of_dvd hn (addOrderOf_dvd_iff_nsmul_eq_zero.mpr he)
  exact hl.trans (mul_le_mul (Nat.cast_le.mpr hd) (norm_le_pi_norm τ i)
    (norm_nonneg _) (Nat.cast_nonneg _))

variable {F : Type} [Field F] [NumberField F] {q r : Ideal (𝓞 F)}
    {θ φ : UnitAddTorus (Axis F)}

theorem annihilates (hθ : q ≤ conductor θ) : Ideal.absNorm q • θ = 0 :=
  (natCast_mem θ _).mp (hθ (Ideal.absNorm_mem q))

/-- Works even for a nonminimal level of either center. -/
theorem separated (hq : q ≠ ⊥) (hr : r ≠ ⊥) (hθ : q ≤ conductor θ)
    (hφ : r ≤ conductor φ) (hne : θ ≠ φ) :
    1 / ((Ideal.absNorm q : ℝ) * Ideal.absNorm r) ≤ dist θ φ := by
  have hn : 0 < Ideal.absNorm q * Ideal.absNorm r :=
    mul_pos (Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp hq))
      (Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp hr))
  have he : (Ideal.absNorm q * Ideal.absNorm r) • (θ - φ) = 0 := by
    rw [smul_sub, mul_comm, mul_smul, annihilates hθ, smul_zero,
      mul_comm, mul_smul, annihilates hφ, smul_zero, sub_zero]
  rw [← Nat.cast_mul,div_le_iff₀ (Nat.cast_pos.mpr hn),dist_eq_norm,mul_comm]
  exact torsion_gap hn he (sub_ne_zero.mpr hne)

theorem center_unique {X δ : ℝ} (hX : 0 < X) (hgap : 2*δ < 1 / X^2)
    (hθ : conductor θ ≠ ⊥) (hθX : (Ideal.absNorm (conductor θ) : ℝ) ≤ X)
    (hφ : conductor φ ≠ ⊥) (hφX : (Ideal.absNorm (conductor φ) : ℝ) ≤ X)
    (α : UnitAddTorus (Axis F)) (ha : dist θ α ≤ δ) (hb : dist φ α ≤ δ) : θ = φ := by
  by_contra hne
  have hd : 1 / X^2 ≤ dist θ φ := by
    refine le_trans ?_ (separated hθ hφ le_rfl le_rfl hne)
    have hq : 0 < Ideal.absNorm (conductor θ) :=
      Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp hθ)
    have hr : 0 < Ideal.absNorm (conductor φ) :=
      Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp hφ)
    rw [sq]
    exact one_div_le_one_div_of_le (by positivity)
      (mul_le_mul hθX hφX (Nat.cast_nonneg _) hX.le)
  rw [dist_comm φ] at hb
  linarith only [ha,hb,hd,hgap,dist_triangle θ α φ]

def displacement (Y : ℝ) (β : J → ℝ) : UnitAddTorus J :=
  fun i => ((β i / Y : ℝ) : UnitAddCircle)

variable {R Y : ℝ} {β γ : J → ℝ}

omit [Fintype J] in
private theorem side (hY : 0 < Y) (hR : 2*R < Y) (hβ : ∀ i, |β i| ≤ R) (i : J) :
    |β i / Y| ≤ R / Y ∧ |β i / Y| < 1 / 2 := by
  rw [abs_div,abs_of_pos hY]
  have h := div_le_div_of_nonneg_right (hβ i) hY.le
  exact ⟨h,h.trans_lt ((div_lt_div_iff₀ hY (by norm_num : (0:ℝ) < 2)).mpr (by linarith))⟩

theorem displacement_bound (hY : 0 < Y) (hR : 0 ≤ R) (hs : 2*R < Y)
    (hβ : ∀ i, |β i| ≤ R) : ‖displacement Y β‖ ≤ R/Y := by
  refine (pi_norm_le_iff_of_nonneg (div_nonneg hR hY.le)).mpr fun i => ?_
  have h := side hY hs hβ i
  rw [displacement, (AddCircle.norm_coe_eq_abs_iff 1 one_ne_zero).mpr
    (by simpa only [abs_one] using h.2.le)]
  exact h.1

omit [Fintype J] in
theorem displacement_inj (hY : 0 < Y) (hs : 2*R < Y)
    (hβ : ∀ i, |β i| ≤ R) (hγ : ∀ i, |γ i| ≤ R)
    (he : displacement Y β = displacement Y γ) : β = γ := by
  have hi {u : J → ℝ} (hu : ∀ i, |u i| ≤ R) (i : J) :
      u i / Y ∈ Set.Ico (-(1/2:ℝ)) (-(1/2:ℝ) + 1) := by
    obtain ⟨h₁,h₂⟩ := abs_lt.mp (side hY hs hu i).2
    exact ⟨h₁.le,by linarith⟩
  funext i
  exact (div_left_inj' hY.ne').mp
    ((AddCircle.coe_eq_coe_iff_of_mem_Ico (hi hβ i) (hi hγ i)).mp (congrFun he i))


/-- Both the center and its real displacement are determined by a point
in the translated box. -/
theorem unique {X : ℝ} (hX : 1 ≤ X) (hR : 0 ≤ R) (hY : 0 < Y)
    (hgap : 2*R*X^2 < Y)
    (hθ : conductor θ ≠ ⊥) (hθX : (Ideal.absNorm (conductor θ) : ℝ) ≤ X)
    (hφ : conductor φ ≠ ⊥) (hφX : (Ideal.absNorm (conductor φ) : ℝ) ≤ X)
    {β γ : Axis F → ℝ} (hβ : ∀ i, |β i| ≤ R) (hγ : ∀ i, |γ i| ≤ R)
    (he : θ + displacement Y β = φ + displacement Y γ) : θ = φ ∧ β = γ := by
  have hx := zero_lt_one.trans_le hX
  have hs : 2*R < Y := lt_of_le_of_lt
    (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hX)) hgap
  have hδ : 2*(R/Y) < 1 / X^2 := by
    rw [← mul_div_assoc, div_lt_div_iff₀ hY (by positivity), one_mul]
    exact hgap
  have hh : θ = φ := by
    refine center_unique hx hδ hθ hθX hφ hφX (θ + displacement Y β) ?_ ?_
    · rw [dist_comm,dist_eq_norm,add_sub_cancel_left]
      exact displacement_bound hY hR hs hβ
    · rw [he,dist_comm,dist_eq_norm,add_sub_cancel_left]
      exact displacement_bound hY hR hs hγ
  rw [hh] at he
  exact ⟨hh,displacement_inj hY hs hβ hγ (add_left_cancel he)⟩

theorem gap (B b : ℝ) :
    ∀ᶠ t : ℕ in atTop, 2 * exp (b*t) * exp (B*t)^2 < TileScales.height t := by
  have ht := tendsto_natCast_atTop_atTop (R := ℝ)
  filter_upwards [ht.eventually (eventually_ge_atTop (b+2*B)),
    ht.eventually (eventually_ge_atTop 1)] with t ht₁ ht₂
  calc
    _ ≤ exp 1 * exp (b*t) * exp (B*t)^2 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (by linarith [add_one_le_exp 1] : 2 ≤ exp 1) (exp_pos _).le) (by positivity)
    _ < TileScales.height t := by
      rw [sq, ← exp_add, ← exp_add, ← exp_add, TileScales.height, exp_lt_exp]
      have he : (b+2*B)*t ≤ (t:ℝ)*t := mul_le_mul_of_nonneg_right ht₁ (Nat.cast_nonneg _)
      have hu : 1 ≤ (t:ℝ)^2 := one_le_pow₀ ht₂
      have hv : (t:ℝ)^2 ≤ (t:ℝ)^3 := pow_le_pow_right₀ ht₂ (by decide)
      linarith

theorem eventual (F : Type) [Field F] [NumberField F] {B : ℝ} (hB : 0 ≤ B) (b : ℝ) :
    ∀ᶠ t : ℕ in atTop, ∀ Y : ℝ, TileScales.height t ≤ Y →
      ∀ θ φ : UnitAddTorus (Axis F),
      conductor θ ≠ ⊥ → (Ideal.absNorm (conductor θ) : ℝ) ≤ exp (B*t) →
      conductor φ ≠ ⊥ → (Ideal.absNorm (conductor φ) : ℝ) ≤ exp (B*t) →
      ∀ β ∈ CenterIntegral.box (Axis F) b t, ∀ γ ∈ CenterIntegral.box (Axis F) b t,
      θ + displacement Y β = φ + displacement Y γ → θ = φ ∧ β = γ := by
  filter_upwards [gap B b] with t ht Y hY θ φ hθ hθX hφ hφX β hβ γ hγ he
  have hy : 0 < Y := lt_of_lt_of_le (exp_pos _) hY
  exact unique (one_le_exp_iff.mpr (mul_nonneg hB (Nat.cast_nonneg t))) (exp_pos _).le
    hy (ht.trans_le hY) hθ hθX hφ hφX
    (fun i => abs_le.mpr ⟨hβ.1 i,hβ.2 i⟩)
    (fun i => abs_le.mpr ⟨hγ.1 i,hγ.2 i⟩) he

end TorusSeparation
#print axioms TorusSeparation.torsion_gap
#print axioms TorusSeparation.annihilates
#print axioms TorusSeparation.separated
#print axioms TorusSeparation.center_unique
#print axioms TorusSeparation.displacement_bound
#print axioms TorusSeparation.displacement_inj
#print axioms TorusSeparation.unique
#print axioms TorusSeparation.gap
#print axioms TorusSeparation.eventual
