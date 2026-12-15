import IdealPacking
import TileProgression

/-!
# Archimedean geometry of a translated tile family

The location bound includes the tile at zero. Sizes of the basis vectors
are measured at all embeddings of the number field. All implied constants
in the bounds are replaced by explicit expressions.
-/
noncomputable section
open NumberField Filter Finset Real
open scoped Classical
namespace TileWindow

variable {F : Type} [Field F] [NumberField F]

theorem finite (F : Type) [Field F] [NumberField F] (R : ℝ) :
    {x : 𝓞 F | ∀ σ : F →+* ℂ, ‖σ (algebraMap (𝓞 F) F x)‖ ≤ R}.Finite := by
  refine Set.Finite.of_finite_image (f := algebraMap (𝓞 F) F) ?_
    (IsFractionRing.injective (𝓞 F) F).injOn
  refine (Embeddings.finite_of_norm_le F ℂ R).subset ?_
  rintro _ ⟨x, hx, rfl⟩
  exact ⟨x.isIntegral_coe, hx⟩

/-- The translates of the basis cube have lower corner M • z. -/
def centers (F : Type) [Field F] [NumberField F] (K H : ℝ) (M : ℕ) : Finset (𝓞 F) :=
  (finite F (K*H/M)).toFinset

variable {K H : ℝ} {M : ℕ} {z x : 𝓞 F}

@[simp] theorem mem_centers : z ∈ centers F K H M ↔
    ∀ σ : F →+* ℂ, ‖σ (algebraMap (𝓞 F) F z)‖ ≤ K*H/M :=
  Set.Finite.mem_toFinset _

theorem packing (F : Type) [Field F] [NumberField F] (hK : 0 ≤ K) (hH : 0 ≤ H) (M : ℕ) :
    ((centers F K H M).card : ℝ) ≤ max 1 ((4*(K*H/M))^Module.finrank ℚ F) := by
  have h := IdealPacking.coset_count (⊤ : Ideal (𝓞 F)) top_ne_bot
    (show 0 ≤ K*H/M by positivity) (centers F K H M)
    (fun _ _ _ _ => Submodule.mem_top) (fun _ hz => mem_centers.mp hz)
  simpa using h

private theorem size_estimate (d : ℕ) {t : ℝ} (hK : 0 ≤ K) (ht : 1 ≤ t)
    (ht' : 32 * ((d:ℝ)+1) * (4*K) ≤ t)
    (hH : 0 < H) (hm : H * exp (-t^2 / (32*((d:ℝ)+1))) ≤ M) :
    (4*(K*H/M))^d ≤ exp (t^2/8) := by
  let a := t^2 / (32*((d:ℝ)+1))
  have ha : 0 ≤ a := by unfold a; positivity
  have ha' : 4*K ≤ a := by
    unfold a
    rw [le_div_iff₀ (by positivity), mul_comm]
    exact ht'.trans (by nlinarith)
  have h₁ : 4*K ≤ exp a := ha'.trans ((le_add_of_nonneg_right zero_le_one).trans (add_one_le_exp _))
  have h₂ : H / M ≤ exp a := by
    have hm' : H / exp a ≤ M := by
      rw [neg_div, exp_neg, ← div_eq_mul_inv] at hm
      exact hm
    have hp : (0:ℝ) < M := (by positivity : 0 < H / exp a).trans_le hm'
    rw [div_le_iff₀ hp, mul_comm]
    exact (div_le_iff₀ (exp_pos a)).mp hm'
  calc
    _ = (4*K * (H/M))^d := by congr 1; ring
    _ ≤ (exp a * exp a)^d := pow_le_pow_left₀ (by positivity)
      (mul_le_mul h₁ h₂ (by positivity) (exp_pos _).le) d
    _ ≤ _ := by
      rw [← exp_add, ← exp_nat_mul, exp_le_exp]
      have he : a * (32 * ((d:ℝ)+1)) = t^2 := div_mul_cancel₀ _ (by positivity)
      rw [← he]
      nlinarith [mul_nonneg ha (Nat.cast_nonneg (α := ℝ) d)]

/-- The bound holds uniformly in the scale and any side satisfying the
lower bound. In particular it applies to H = exp (10 t^3). -/
theorem count (F : Type) [Field F] [NumberField F] (hK : 0 ≤ K) :
    ∀ᶠ t : ℕ in atTop, ∀ H : ℝ, 0 < H → ∀ M : ℕ,
      H * exp (-(t:ℝ)^2/(32*((Module.finrank ℚ F:ℝ)+1))) ≤ M →
      ((centers F K H M).card:ℝ) ≤ exp ((t:ℝ)^2/8) := by
  have h := tendsto_natCast_atTop_atTop (R := ℝ)
  filter_upwards [h.eventually (eventually_ge_atTop 1),
    h.eventually (eventually_ge_atTop (32*((Module.finrank ℚ F:ℝ)+1)*(4*K)))] with t ht ht'
  intro H hH M hm
  exact (packing F hK hH.le M).trans (max_le (one_le_exp_iff.mpr (by positivity))
    (size_estimate _ hK ht ht' hH hm))

variable {J : Type*} [Fintype J] (b : Module.Basis J ℤ (𝓞 F))

def radius (K : ℝ) : ℝ :=
  K + ∑ σ : F →+* ℂ, ∑ i, ‖σ (algebraMap (𝓞 F) F (b i))‖

theorem radius_nonneg (hK : 0 ≤ K) : 0 ≤ radius b K := by
  unfold radius
  positivity

/-- The absolute position of a point of a translated tile. -/
theorem point (hH : 0 < H) (hm : 0 < M) (hM : (M:ℝ) ≤ H)
    (hz : z ∈ centers F K H M) (n : J → Fin M) (σ : F →+* ℂ) :
    ‖σ (algebraMap (𝓞 F) F (M • z + ∑ i, ((n i).val : ℤ) • b i))‖ ≤ radius b K * H := by
  let f := σ.comp (algebraMap (𝓞 F) F)
  have hp : 0 < (M:ℝ) := by exact_mod_cast hm
  have h₀ : ‖f (M • z)‖ ≤ K * H := by
    rw [map_nsmul, nsmul_eq_mul, norm_mul, Complex.norm_natCast, mul_comm]
    exact (le_div_iff₀ hp).mp (mem_centers.mp hz σ)
  have h₁ : ‖f (∑ i, ((n i).val : ℤ) • b i)‖ ≤ (∑ i, ‖f (b i)‖) * H := by
    rw [map_sum, sum_mul]
    refine (norm_sum_le _ _).trans (sum_le_sum fun i _ => ?_)
    rw [map_zsmul, zsmul_eq_mul, norm_mul, Int.cast_natCast, Complex.norm_natCast, mul_comm]
    exact mul_le_mul_of_nonneg_left
      ((Nat.cast_le.mpr (n i).isLt.le).trans hM) (norm_nonneg _)
  have h₂ := single_le_sum (f := fun τ : F →+* ℂ => ∑ i, ‖τ (algebraMap (𝓞 F) F (b i))‖)
    (fun _ _ => sum_nonneg fun _ _ => norm_nonneg _) (mem_univ σ)
  change ‖f _‖ ≤ _
  rw [map_add, radius, add_mul]
  exact (norm_add_le _ _).trans (add_le_add h₀ (h₁.trans (mul_le_mul_of_nonneg_right h₂ hH.le)))

theorem points (hH : 0 < H) (hm : 0 < M) (hM : (M:ℝ) ≤ H)
    (hz : z ∈ centers F K H M) (hx : x ∈ TileProgression.points b (M • z) M)
    (σ : F →+* ℂ) : ‖σ (algebraMap (𝓞 F) F x)‖ ≤ radius b K * H := by
  obtain ⟨n, _, rfl⟩ := mem_image.mp hx
  rw [Module.Basis.equivFun_symm_apply]
  exact point b hH hm hM hz n σ

end TileWindow
#print axioms TileWindow.finite
#print axioms TileWindow.packing
#print axioms TileWindow.count
#print axioms TileWindow.point
#print axioms TileWindow.points
