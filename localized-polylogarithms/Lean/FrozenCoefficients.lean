import ConductorSplit
import FreeUnits

/-!
# Frozen coefficients on disjoint sets of labels

Distinct labels have coprime supports. Roughness excludes the prime
divisors of either fixed coefficient, so incorporating the prescribed
factors preserves coprimality. When a prescribed prime divides the
original conductor it survives in the other two reduced conductors.
-/
noncomputable section
open NumberField Finset
open scoped Classical
namespace FrozenCoefficients

variable {F : Type} [Field F] [NumberField F] {C J : Type*}
    {S : C → Finset (𝓞 F)} {T U : Finset C} {z : C → 𝓞 F}
    {a b : 𝓞 F} {q D : Ideal (𝓞 F)} {X : ℝ}

omit [NumberField F] in
theorem span (a : 𝓞 F) (T : Finset C) (z : C → 𝓞 F) :
    Ideal.span {a * ∏ j ∈ T, z j} =
      Ideal.span {a} * ∏ j ∈ T, Ideal.span {z j} := by
  rw [Ideal.prod_span_singleton, Ideal.span_singleton_mul_span_singleton]

theorem pair (q : Ideal (𝓞 F)) (hd : Disjoint T U) (hD : D ≠ ⊥) (ha : a ≠ 0) (hb : b ≠ 0)
    (hn : (Ideal.absNorm D : ℝ) * Ideal.absNorm (Ideal.span {a}) *
      Ideal.absNorm (Ideal.span {b}) ≤ X) (hz : ∀ j ∈ T ∪ U, z j ∈ S j) :
    FrozenLaws.Allowed F S X (T ∪ U)
      (D * (q ⊔ Ideal.span {a * ∏ j ∈ T, z j}) * (q ⊔ Ideal.span {b * ∏ j ∈ U, z j})) := by
  apply ConductorSplit.allowed q hd (span a T z) (span b U z) _ _ hz
  · exact mul_ne_zero (mul_ne_zero hD (mt Ideal.span_singleton_eq_bot.mp ha))
      (mt Ideal.span_singleton_eq_bot.mp hb)
  · simpa only [map_mul,Nat.cast_mul] using hn

theorem shared (D B E : Ideal (𝓞 F)) (a : 𝓞 F) {p : RoughPrime.Pr F}
    (hp : q ≤ p.asIdeal) {i : C} (hi : i ∈ T) (hx : z i ∈ p.asIdeal) :
    p.asIdeal ∣ D * (q ⊔ Ideal.span {a * ∏ j ∈ T, z j}) * (q ⊔ E) ∧
    p.asIdeal ∣ D * (q ⊔ Ideal.span {a * ∏ j ∈ T, z j}) * (q ⊔ B) := by
  apply ConductorSplit.shared D B E (Ideal.dvd_iff_le.mpr hp)
  rw [span]
  exact dvd_mul_of_dvd_right (dvd_trans
    (Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem _).mpr hx))
    (dvd_prod_of_mem (fun j => Ideal.span {z j}) hi)) _

variable [Fintype J] {β : Module.Basis J ℤ (𝓞 F)} {P : GlobalSieve.Family J C}
    {H W cap Y ε : ℝ} {w : C → 𝓞 F → ℝ}

theorem nonzero (G : GlobalSieve.Discrete β P H W cap Y ε S w)
    (ha : a ≠ 0) (hz : ∀ j ∈ T, z j ∈ S j) : a * ∏ j ∈ T, z j ≠ 0 :=
  mul_ne_zero ha (prod_ne_zero_iff.mpr fun j hj => (G.valid j _ (hz j hj)).1)

theorem coprime (G : GlobalSieve.Discrete β P H W cap Y ε S w)
    (hd : Disjoint T U) (hab : IsCoprime a b) (ha : a ≠ 0) (hb : b ≠ 0)
    (hna : (Ideal.absNorm (Ideal.span {a}) : ℝ) ≤ W)
    (hnb : (Ideal.absNorm (Ideal.span {b}) : ℝ) ≤ W)
    (hz : ∀ j ∈ T ∪ U, z j ∈ S j) :
    IsCoprime (a * ∏ j ∈ T, z j) (b * ∏ j ∈ U, z j) := by
  have ht := fun i (hi : i ∈ T) => hz i (mem_union_left _ hi)
  have hu := fun j (hj : j ∈ U) => hz j (mem_union_right _ hj)
  refine (hab.mul_right (IsCoprime.prod_right ?_)).mul_left
    ((IsCoprime.prod_left ?_).mul_right (IsCoprime.prod_left ?_))
  · intro j hj
    exact (Ideal.isCoprime_span_singleton_iff _ _).mp
      (FreeUnits.coprime_small (mt Ideal.span_singleton_eq_bot.mp ha) hna
        (G.valid j _ (hu j hj)).2.1).symm
  · intro i hi
    exact (Ideal.isCoprime_span_singleton_iff _ _).mp
      (FreeUnits.coprime_small (mt Ideal.span_singleton_eq_bot.mp hb) hnb
        (G.valid i _ (ht i hi)).2.1)
  · intro i hi
    refine IsCoprime.prod_right fun j hj => ?_
    exact G.separate i j (fun e => disjoint_left.mp hd hi (e.symm ▸ hj))
      _ (ht i hi) _ (hu j hj)

theorem large (G : GlobalSieve.Discrete β P H W cap Y ε S w) (hW : 0 < W)
    (hq : q ≠ ⊥) {i : C} {x : 𝓞 F} (hx : x ∈ S i) {p : RoughPrime.Pr F}
    (hp : q ≤ p.asIdeal) (hpx : x ∈ p.asIdeal) :
    W < (Ideal.absNorm p.asIdeal : ℝ) ∧ W < (Ideal.absNorm q : ℝ) := by
  have h : W < (Ideal.absNorm p.asIdeal : ℝ) := lt_of_not_ge fun he =>
    (G.valid i x hx).2.1 p ((SingularProduct.mem_primesUpTo F hW p).mpr he) hpx
  exact ⟨h,h.trans_le (Nat.cast_le.mpr (Nat.le_of_dvd
    (Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp hq))
    (Ideal.absNorm_dvd_absNorm_of_le hp)))⟩

end FrozenCoefficients

#print axioms FrozenCoefficients.span
#print axioms FrozenCoefficients.pair
#print axioms FrozenCoefficients.shared
#print axioms FrozenCoefficients.nonzero
#print axioms FrozenCoefficients.coprime
#print axioms FrozenCoefficients.large
