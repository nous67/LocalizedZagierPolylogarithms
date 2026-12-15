import FrozenFrame
import CandidateCount

/-!
# Uniform conductor families for disjoint frozen sets

A single exponential bound covers every finite family of admissible
conductors at the given scale. Each conductor comes with all three
reduced levels, using one additional unit of exponential precision for
the fixed coefficients.
-/
noncomputable section
open NumberField Finset Filter Real Module.Free
open scoped Classical
namespace ArcFamily

private theorem constants (x : ℝ) :
    ∀ᶠ t : ℕ in atTop, x ≤ exp (t:ℝ) ∧ x ≤ exp ((t:ℝ)^2) := by
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_ge_atTop x)]
    with t ht
  constructor
  · exact (ht.trans (le_add_of_nonneg_right zero_le_one)).trans (add_one_le_exp _)
  · exact (show x ≤ (t:ℝ)^2 + 1 by nlinarith [sq_nonneg ((t:ℝ)-1)]).trans (add_one_le_exp _)

variable (F : Type) [Field F] [NumberField F] {C : Type*} [Fintype C]
    (P : GlobalSieve.Family (ChooseBasisIndex ℤ (𝓞 F)) C)
    {S : ℕ → C → Finset (𝓞 F)} {w : ℕ → C → 𝓞 F → ℝ}

theorem explicit
    (h : ∀ i : C, ∀ y ∈ P.Z i, ∀ w, mixedEmbedding.normAtPlace w (TileApprox.chart F y) ≠ 0)
    (hg : FrozenLaws.Good F P S w) {a b c : 𝓞 F}
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (hab : IsCoprime a b) (hac : IsCoprime a c) (hbc : IsCoprime b c)
    {b₀ : ℝ} (hb₀ : 0 ≤ b₀) :
    ∀ᶠ t : ℕ in atTop, ∀ (Tx Ty Tz : Finset C) (z : C → 𝓞 F)
      (V : Finset (Ideal (𝓞 F))),
      Disjoint Tx Ty → Disjoint Tx Tz → Disjoint Ty Tz →
      (∀ j ∈ Tx ∪ Ty ∪ Tz, z j ∈ S t j) →
      (∀ q ∈ V, q ≠ ⊥ ∧ ∃ D : Ideal (𝓞 F), D ≠ ⊥ ∧ (Ideal.absNorm D : ℝ) ≤ exp (b₀*t) ∧
        q ∣ D * Ideal.span {a * ∏ j ∈ Tx, z j} * Ideal.span {b * ∏ j ∈ Ty, z j} *
          Ideal.span {c * ∏ j ∈ Tz, z j}) →
      (V.card : ℝ) ≤ exp ((2*b₀+1+(10*(Module.finrank ℚ F : ℝ)+1)*Fintype.card C)*t) ∧
      (∀ j ∈ Tx ∪ Ty ∪ Tz, RoughPrime.rough F (exp ((t:ℝ)^2)) (z j)) ∧
      ∀ q ∈ V, FrozenFrame.Frame F (S t) (exp ((b₀+1)*t)) q
        (a * ∏ j ∈ Tx, z j) (b * ∏ j ∈ Ty, z j) (c * ∏ j ∈ Tz, z j)
        (Ty ∪ Tz) (Tx ∪ Tz) (Tx ∪ Ty) := by
  obtain ⟨_,R,_,hR,hbox⟩ := SupportWindow.bounds F P h
  have hM : Ideal.span {a*b*c} ≠ ⊥ :=
    mt Ideal.span_singleton_eq_bot.mp (mul_ne_zero (mul_ne_zero ha hb) hc)
  filter_upwards [hg 0 b₀ le_rfl hb₀, constants (Ideal.absNorm (Ideal.span {a})),
      constants (Ideal.absNorm (Ideal.span {b})), constants (Ideal.absNorm (Ideal.span {c})),
      constants (Ideal.absNorm (Ideal.span {a*b*c})),
      CandidateCount.uniform _ hM (Fintype.card C) R b₀ hR]
    with t law hna hnb hnc hnm count Tx Ty Tz z V hxy hxz hyz hz hv
  have valid := fun j hj => law.1.valid j _ (hz j hj)
  have rough := fun j hj => (valid j hj).2.1
  refine ⟨?_,rough,?_⟩
  · refine count (Tx ∪ Ty ∪ Tz) z V (card_le_univ _) (fun j hj => (valid j hj).1)
      rough (fun j hj σ => (hbox _ (exp_pos _) j _ (valid j hj).2.2 σ).2) ?_
    intro q hq
    obtain ⟨_,D,hD,hx,hd⟩ := hv q hq
    refine ⟨D,hD,hx,hd.trans (dvd_of_eq ?_)⟩
    rw [FrozenCoefficients.span a Tx z,FrozenCoefficients.span b Ty z,
      FrozenCoefficients.span c Tz z,prod_union (disjoint_union_left.mpr ⟨hxz,hyz⟩),
      prod_union hxy,← Ideal.span_singleton_mul_span_singleton,
      ← Ideal.span_singleton_mul_span_singleton]
    ac_rfl
  · intro q hq
    obtain ⟨hq0,D,hD,hx,hd⟩ := hv q hq
    refine FrozenFrame.frame law.1 hq0 hD ha hb hc hab hac hbc hna.2 hnb.2 hnc.2
      hxy hxz hyz hz ?_ hd
    rw [add_mul,one_mul,exp_add]
    exact mul_le_mul hx hnm.1 (Nat.cast_nonneg _) (exp_pos _).le

theorem uniform
    (h : ∀ i : C, ∀ y ∈ P.Z i, ∀ w, mixedEmbedding.normAtPlace w (TileApprox.chart F y) ≠ 0)
    (hg : FrozenLaws.Good F P S w) {a b c : 𝓞 F}
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (hab : IsCoprime a b) (hac : IsCoprime a c) (hbc : IsCoprime b c)
    {b₀ : ℝ} (hb₀ : 0 ≤ b₀) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ t : ℕ in atTop, ∀ (Tx Ty Tz : Finset C) (z : C → 𝓞 F)
      (V : Finset (Ideal (𝓞 F))),
      Disjoint Tx Ty → Disjoint Tx Tz → Disjoint Ty Tz →
      (∀ j ∈ Tx ∪ Ty ∪ Tz, z j ∈ S t j) →
      (∀ q ∈ V, q ≠ ⊥ ∧ ∃ D : Ideal (𝓞 F), D ≠ ⊥ ∧ (Ideal.absNorm D : ℝ) ≤ exp (b₀*t) ∧
        q ∣ D * Ideal.span {a * ∏ j ∈ Tx, z j} * Ideal.span {b * ∏ j ∈ Ty, z j} *
          Ideal.span {c * ∏ j ∈ Tz, z j}) →
      (V.card : ℝ) ≤ exp (K*t) ∧
      (∀ j ∈ Tx ∪ Ty ∪ Tz, RoughPrime.rough F (exp ((t:ℝ)^2)) (z j)) ∧
      ∀ q ∈ V, FrozenFrame.Frame F (S t) (exp ((b₀+1)*t)) q
        (a * ∏ j ∈ Tx, z j) (b * ∏ j ∈ Ty, z j) (c * ∏ j ∈ Tz, z j)
        (Ty ∪ Tz) (Tx ∪ Tz) (Tx ∪ Ty) := by
  exact ⟨2*b₀+1+(10*(Module.finrank ℚ F : ℝ)+1)*Fintype.card C, by positivity,
    explicit F P h hg ha hb hc hab hac hbc hb₀⟩

end ArcFamily

#print axioms ArcFamily.explicit
#print axioms ArcFamily.uniform
