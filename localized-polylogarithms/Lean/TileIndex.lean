import PrimeSieve
import TileScales

/-!
# Counting the simultaneous modulus and unit-class tests

The sieve tests only nonzero ideals. The ideal series at 2 controls
the sum of their residue-unit cardinalities at every positive cutoff.
-/

noncomputable section
open Ideal NumberField IsDedekindDomain Filter
open scoped Classical
namespace TileIndex

variable (F : Type) [Field F] [NumberField F]

/-- The integral moduli in the sieve, including the unit ideal once X ≥ 1. -/
def moduli (X : ℝ) : Finset (Ideal (𝓞 F)) :=
  ((finite_setOf_absNorm_le (S := 𝓞 F) ⌊X⌋₊).toFinset).filter (fun q => q ≠ ⊥)

theorem mem {X : ℝ} (hX : 0 < X) (q : Ideal (𝓞 F)) :
    q ∈ moduli F X ↔ q ≠ ⊥ ∧ (absNorm q : ℝ) ≤ X := by
  rw [moduli, Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_setOf_eq,
    Nat.le_floor_iff hX.le, and_comm]

abbrev G {X : ℝ} (q : ↥(moduli F X)) := (𝓞 F ⧸ q.val)ˣ

theorem ne_bot {X : ℝ} (q : ↥(moduli F X)) : q.val ≠ ⊥ :=
  (Finset.mem_filter.mp q.property).2

theorem finite_quotient {X : ℝ} (q : ↥(moduli F X)) : Finite (𝓞 F ⧸ q.val) :=
  (Ideal.absNorm_ne_zero_iff q.val).mp (mt Ideal.absNorm_eq_zero_iff.mp (ne_bot F q))

def enumG {X : ℝ} (q : ↥(moduli F X)) : Fintype (G F q) := by
  letI := finite_quotient F q
  exact Fintype.ofFinite _

theorem card_le {X : ℝ} (q : ↥(moduli F X)) : Nat.card (G F q) ≤ absNorm q.val := by
  letI := finite_quotient F q
  change Nat.card (G F q) ≤ Nat.card (𝓞 F ⧸ q.val)
  exact Nat.card_le_card_of_injective Units.val Units.val_injective

def zetaBound : ℝ := (dedekindZeta F 2).re

theorem zeta_eq :
    zetaBound F = ∑' q : Ideal (𝓞 F), 1 / (absNorm q : ℝ)^2 := by
  have h := PrimeSieve.zeta_ideal_sum F (s := 2) (by norm_num)
  norm_num at h
  rw [zetaBound, ← h, Complex.ofReal_re]
  simp only [one_div]

theorem zeta_nonneg : 0 ≤ zetaBound F := by
  rw [zeta_eq]
  exact tsum_nonneg (fun _ => by positivity)

theorem count {X : ℝ} (hX : 0 < X) :
    (∑ q : ↥(moduli F X), (Nat.card (G F q) : ℝ)) ≤ zetaBound F * X^3 := by
  have hsum : Summable (fun J : Ideal (𝓞 F) => 1 / (absNorm J : ℝ)^2) := by
    simpa using SingularProduct.ideal_series F 2 (by norm_num)
  calc
    _ ≤ ∑ q : ↥(moduli F X), 1 / (absNorm q.val : ℝ)^2 * X^3 := by
      refine Finset.sum_le_sum fun q _ => ?_
      have hp : 0 < (absNorm q.val : ℝ) :=
        Nat.cast_pos.mpr (Nat.pos_of_ne_zero (mt absNorm_eq_zero_iff.mp (ne_bot F q)))
      have hx : (absNorm q.val : ℝ) ≤ X := ((mem F hX q.val).mp q.property).2
      have hle : (Nat.card (G F q) : ℝ) ≤ absNorm q.val := by exact_mod_cast card_le F q
      refine hle.trans ?_
      rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ (by positivity : 0 < (absNorm q.val:ℝ)^2),
        ← pow_succ']
      exact pow_le_pow_left₀ hp.le hx 3
    _ ≤ _ := by
      rw [← Finset.sum_mul, Finset.sum_coe_sort (moduli F X)
        (fun q => 1 / (absNorm q : ℝ)^2), zeta_eq]
      exact mul_le_mul_of_nonneg_right
        (hsum.sum_le_tsum _ (fun q _ => by positivity)) (by positivity)

theorem prime : Nonempty (HeightOneSpectrum (𝓞 F)) := by
  obtain ⟨p,hp⟩ := Ideal.exists_maximal (𝓞 F)
  exact ⟨⟨p, hp.isPrime, Ring.ne_bot_of_isMaximal_of_not_isField hp
    (RingOfIntegers.not_isField F)⟩⟩

/-- At most exp(t²/4) simultaneous tests for any allowed family of tiles.
The extra summand 1 accounts for testing the entire tile. -/
theorem tests (m : ℕ) {B : ℝ} (hb : 0 ≤ B) :
    ∀ᶠ t : ℕ in atTop, ∀ Z : ℕ, (Z : ℝ) ≤ Real.exp ((t:ℝ)^2/8) →
      (m:ℝ) * Z * ((∑ q : ↥(moduli F (Real.exp (B*t))), (Nat.card (G F q) : ℝ)) + 1) ≤
        Real.exp ((t:ℝ)^2/4) := by
  let D := max (m:ℝ) (zetaBound F)
  have hm : (m:ℝ) ≤ D := le_max_left _ _
  have hz : zetaBound F ≤ D := le_max_right _ _
  have hd := (Nat.cast_nonneg m).trans hm
  filter_upwards [TileScales.tests hd hb] with t ht Z hZ
  refine le_trans ?_ ht.2
  apply mul_le_mul (mul_le_mul hm hZ (by positivity) hd) _ (by positivity) (by positivity)
  apply add_le_add_right
  refine (count F (Real.exp_pos (B*t))).trans ?_
  rw [← Real.exp_nat_mul, Nat.cast_ofNat, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right hz (Real.exp_pos _).le

end TileIndex
#print axioms TileIndex.mem
#print axioms TileIndex.card_le
#print axioms TileIndex.zeta_eq
#print axioms TileIndex.count
#print axioms TileIndex.prime
#print axioms TileIndex.tests
