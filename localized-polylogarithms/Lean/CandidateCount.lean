import ProductFibers
import TileIndex
import TileLaws

/-!
# Number of possible source conductors for a prescribed tuple

If q divides D M, its factors split between a divisor of D and
a divisor of M. The former stays among the bounded moduli and the
latter has at most two choices per prime counted with multiplicity.
-/
noncomputable section
open NumberField Finset Real Filter UniqueFactorizationMonoid TileScales
open scoped Classical
namespace CandidateCount

variable {F : Type} [Field F] [NumberField F]

theorem bound {M : Ideal (𝓞 F)} (hM : M ≠ ⊥) {X : ℝ} (T : Finset (Ideal (𝓞 F)))
    (h : ∀ q ∈ T, ∃ D : Ideal (𝓞 F), D ≠ ⊥ ∧ (Ideal.absNorm D : ℝ) ≤ X ∧ q ∣ D*M) :
    T.card ≤ (TileIndex.moduli F X).card * 2^ProductFibers.omega M := by
  let S := (normalizedFactors M).powerset.toFinset.image Multiset.prod
  have hS : S.card ≤ 2^ProductFibers.omega M :=
    card_image_le.trans ((Multiset.toFinset_card_le _).trans_eq (Multiset.card_powerset _))
  let f := fun p : Ideal (𝓞 F) × Ideal (𝓞 F) => p.1 * p.2
  have sub : T ⊆ ((TileIndex.moduli F X) ×ˢ S).image f := by
    intro q hq
    obtain ⟨D,hD,hx,hd⟩ := h q hq
    obtain ⟨d,g,he,hg,rfl⟩ := exists_dvd_and_dvd_of_dvd_mul hd
    refine mem_image.mpr ⟨(d,g),mem_product.mpr ⟨?_,?_⟩,rfl⟩
    · have hn : 0 < Ideal.absNorm D :=
        Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp hD)
      have hp : 0 < X := (Nat.cast_pos.mpr hn).trans_le hx
      refine (TileIndex.mem F hp d).mpr ⟨ne_zero_of_dvd_ne_zero hD he, ?_⟩
      exact (Nat.cast_le.mpr (Nat.le_of_dvd hn (map_dvd Ideal.absNorm he))).trans hx
    · have hg' : g ≠ 0 := ne_zero_of_dvd_ne_zero hM hg
      exact mem_image.mpr ⟨normalizedFactors g,
        Multiset.mem_toFinset.mpr (Multiset.mem_powerset.mpr
          ((dvd_iff_normalizedFactors_le_normalizedFactors hg' hM).mp hg)),
        prod_normalizedFactors_eq_self hg'⟩
  refine (card_le_card sub).trans (card_image_le.trans ?_)
  rw [card_product]
  exact Nat.mul_le_mul_left _ hS

theorem moduli (F : Type) [Field F] [NumberField F] {X : ℝ} (hX : 0 < X) :
    ((TileIndex.moduli F X).card : ℝ) ≤ TileIndex.zetaBound F * X^2 := by
  have hsum : Summable (fun J : Ideal (𝓞 F) => 1 / (Ideal.absNorm J : ℝ)^2) := by
    simpa using SingularProduct.ideal_series F 2 (by norm_num)
  calc
    _ = ∑ _ ∈ TileIndex.moduli F X, (1 : ℝ) := by simp
    _ ≤ ∑ q ∈ TileIndex.moduli F X, 1 / (Ideal.absNorm q : ℝ)^2 * X^2 := by
      refine sum_le_sum fun q hq => ?_
      obtain ⟨hne,hle⟩ := (TileIndex.mem F hX q).mp hq
      have hp : 0 < (Ideal.absNorm q : ℝ) :=
        Nat.cast_pos.mpr (Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp hne))
      rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ (by positivity : 0 < (Ideal.absNorm q:ℝ)^2),
        one_mul]
      exact pow_le_pow_left₀ hp.le hle 2
    _ ≤ _ := by
      rw [← sum_mul, TileIndex.zeta_eq]
      exact mul_le_mul_of_nonneg_right
        (hsum.sum_le_tsum _ (fun q _ => by positivity)) (by positivity)

theorem uniform (M : Ideal (𝓞 F)) (hM : M ≠ ⊥) (k : ℕ) (A b : ℝ) (ha : 0 ≤ A) :
    ∀ᶠ t : ℕ in atTop, ∀ {C : Type*} (S : Finset C) (z : C → 𝓞 F)
      (T : Finset (Ideal (𝓞 F))), S.card ≤ k →
      (∀ j ∈ S, z j ≠ 0) → (∀ j ∈ S, RoughPrime.rough F (exp ((t:ℝ)^2)) (z j)) →
      (∀ j ∈ S, ∀ σ : F →+* ℂ, ‖σ (algebraMap (𝓞 F) F (z j))‖ ≤ A * height t) →
      (∀ q ∈ T, ∃ D : Ideal (𝓞 F), D ≠ ⊥ ∧ (Ideal.absNorm D : ℝ) ≤ exp (b*t) ∧
        q ∣ D * (M * ∏ j ∈ S, Ideal.span {z j})) →
      (T.card : ℝ) ≤ exp ((2*b+1+(10*(Module.finrank ℚ F : ℝ)+1)*k)*t) := by
  let d := Module.finrank ℚ F
  let V := TileIndex.zetaBound F * 2^ProductFibers.omega M
  have hv : ∀ᶠ t : ℕ in atTop, V ≤ (t:ℝ) :=
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_ge_atTop V)
  filter_upwards [hv, TileLaws.eventual F Unit ha (le_refl (0:ℝ)), eventually_gt_atTop (0:ℕ)]
    with t ht hj ht0
  intro C S z T hs hz hr hbox hT
  let I := fun j => Ideal.span {z j}
  let N := ∏ j ∈ S, I j
  have hi : ∀ j ∈ S, I j ≠ 0 := fun j h => mt Ideal.span_singleton_eq_bot.mp (hz j h)
  have hn : N ≠ 0 := prod_ne_zero_iff.mpr hi
  let K := (10*d+1)*t
  have hω : ProductFibers.omega N ≤ k*K := by
    rw [show N = ∏ j ∈ S, I j from rfl, ProductFibers.omega_prod S I hi]
    have hw : 1 < exp ((t:ℝ)^2) := Real.one_lt_exp_iff.mpr (by positivity)
    calc
      _ ≤ ∑ _ ∈ S, K := sum_le_sum fun j h =>
        ProductFibers.omega_le hw (hz j h) (hr j h)
          ((ProductFibers.norm_le (hbox j h)).trans_lt hj.2.2.1)
      _ ≤ _ := by simpa only [sum_const, smul_eq_mul] using Nat.mul_le_mul_right K hs
  have hpow : (2:ℝ)^ProductFibers.omega N ≤ exp ((10*(d:ℝ)+1)*k*t) := by
    calc
      _ ≤ (2:ℝ)^(k*K) := pow_le_pow_right₀ (by norm_num) hω
      _ ≤ (exp 1)^(k*K) := pow_le_pow_left₀ (by norm_num)
        (by linarith [add_one_le_exp 1]) _
      _ = _ := by
        rw [← exp_nat_mul]
        congr 1
        unfold K
        push_cast
        ring
  have hv' : V ≤ exp t := ht.trans ((le_add_of_nonneg_right zero_le_one).trans (add_one_le_exp _))
  have hprod : ProductFibers.omega (M*N) = ProductFibers.omega M + ProductFibers.omega N := by
    unfold ProductFibers.omega
    rw [normalizedFactors_mul hM hn, Multiset.card_add]
  have hb := bound (M := M*N) (mul_ne_zero hM hn) T hT
  rw [hprod] at hb
  refine (Nat.cast_le (α := ℝ) |>.mpr hb).trans ?_
  rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, pow_add]
  calc
    _ ≤ TileIndex.zetaBound F * exp (b*t)^2 *
        (2^ProductFibers.omega M * 2^ProductFibers.omega N) :=
      mul_le_mul_of_nonneg_right (moduli F (exp_pos _)) (by positivity)
    _ = V * exp (b*t)^2 * 2^ProductFibers.omega N := by unfold V; ring
    _ ≤ exp t * exp (b*t)^2 * exp ((10*(d:ℝ)+1)*k*t) :=
      mul_le_mul (mul_le_mul_of_nonneg_right hv' (sq_nonneg _)) hpow (by positivity) (by positivity)
    _ = _ := by
      rw [sq, ← exp_add, ← exp_add, ← exp_add]
      congr 1
      unfold d
      ring

end CandidateCount
#print axioms CandidateCount.bound
#print axioms CandidateCount.moduli
#print axioms CandidateCount.uniform
