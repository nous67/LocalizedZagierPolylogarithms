import FrozenCoefficients

/-!
# Three simultaneous reduced conductors on prescribed data

The full conductor need only divide the prescribed modulus. Each reduced
conductor is allowed on the two other sets of labels. A common small
ideal, obtained by multiplying D by the three fixed coefficients, works
for all three choices, without any coprimality hypothesis on D.
-/
noncomputable section
open NumberField Finset
open scoped Classical
namespace FrozenFrame

structure Frame (F : Type) [Field F] [NumberField F] {C : Type*}
    (S : C → Finset (𝓞 F)) (X : ℝ) (q : Ideal (𝓞 F)) (a b c : 𝓞 F)
    (A B C₀ : Finset C) : Prop where
  hq : q ≠ ⊥
  ab : IsCoprime a b
  ac : IsCoprime a c
  bc : IsCoprime b c
  levels : ∃ r s u : Ideal (𝓞 F),
    q = (q ⊔ Ideal.span {a}) * r ∧ q = (q ⊔ Ideal.span {b}) * s ∧
    q = (q ⊔ Ideal.span {c}) * u ∧ FrozenLaws.Allowed F S X A r ∧
    FrozenLaws.Allowed F S X B s ∧ FrozenLaws.Allowed F S X C₀ u

variable {F : Type} [Field F] [NumberField F] {C J : Type*}
    {S : C → Finset (𝓞 F)} {Tx Ty Tz : Finset C} {z : C → 𝓞 F}
    {a b c : 𝓞 F} {q D : Ideal (𝓞 F)} {X : ℝ}

/-- Strip one arbitrary multiplier A, keeping the other two label sets. -/
theorem level {A : Ideal (𝓞 F)} {d : 𝓞 F}
    (hq : q ≠ ⊥) (hD : D ≠ ⊥) (hd0 : d ≠ 0) (hbc : b*c ∣ d)
    (hdis : Disjoint Ty Tz) (hz : ∀ j ∈ Ty ∪ Tz, z j ∈ S j)
    (hn : (Ideal.absNorm D : ℝ) * Ideal.absNorm (Ideal.span {d}) ≤ X)
    (hd : q ∣ D * Ideal.span {b * ∏ j ∈ Ty, z j} * Ideal.span {c * ∏ j ∈ Tz, z j} * A) :
    ∃ r, q = (q ⊔ A) * r ∧ FrozenLaws.Allowed F S X (Ty ∪ Tz) r := by
  obtain ⟨r,hr⟩ := (show q ⊔ A ∣ q from Ideal.dvd_iff_le.mpr le_sup_left)
  refine ⟨r,hr,D * Ideal.span {d},z,mul_ne_zero hD (mt Ideal.span_singleton_eq_bot.mp hd0),
    ?_,hz,Ideal.dvd_iff_le.mpr ((ConductorSplit.reduced hq hr).mp (Ideal.dvd_iff_le.mp ?_))⟩
  · simpa only [map_mul,Nat.cast_mul] using hn
  · refine dvd_trans hd ?_
    obtain ⟨e,he⟩ := hbc
    rw [FrozenCoefficients.span b Ty z,FrozenCoefficients.span c Tz z,
      he,← Ideal.span_singleton_mul_span_singleton,← Ideal.span_singleton_mul_span_singleton,
      prod_union hdis]
    exact ⟨Ideal.span {e},by ac_rfl⟩

variable [Fintype J] {β : Module.Basis J ℤ (𝓞 F)} {P : GlobalSieve.Family J C}
    {H W cap Y ε : ℝ} {w : C → 𝓞 F → ℝ}

theorem frame (G : GlobalSieve.Discrete β P H W cap Y ε S w)
    (hq : q ≠ ⊥) (hD : D ≠ ⊥) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (hab : IsCoprime a b) (hac : IsCoprime a c) (hbc : IsCoprime b c)
    (hna : (Ideal.absNorm (Ideal.span {a}) : ℝ) ≤ W)
    (hnb : (Ideal.absNorm (Ideal.span {b}) : ℝ) ≤ W)
    (hnc : (Ideal.absNorm (Ideal.span {c}) : ℝ) ≤ W)
    (hdxy : Disjoint Tx Ty) (hdxz : Disjoint Tx Tz) (hdyz : Disjoint Ty Tz)
    (hz : ∀ j ∈ Tx ∪ Ty ∪ Tz, z j ∈ S j)
    (hn : (Ideal.absNorm D : ℝ) * Ideal.absNorm (Ideal.span {a*b*c}) ≤ X)
    (hd : q ∣ D * Ideal.span {a * ∏ j ∈ Tx, z j} *
      Ideal.span {b * ∏ j ∈ Ty, z j} * Ideal.span {c * ∏ j ∈ Tz, z j}) :
    Frame F S X q (a * ∏ j ∈ Tx, z j) (b * ∏ j ∈ Ty, z j)
      (c * ∏ j ∈ Tz, z j) (Ty ∪ Tz) (Tx ∪ Tz) (Tx ∪ Ty) := by
  have hxy : ∀ j ∈ Tx ∪ Ty, z j ∈ S j := fun j hj => hz j (mem_union_left _ hj)
  have hxz : ∀ j ∈ Tx ∪ Tz, z j ∈ S j := by
    intro j hj
    apply hz
    simp only [mem_union] at hj ⊢
    tauto
  have hyz : ∀ j ∈ Ty ∪ Tz, z j ∈ S j := by
    intro j hj
    apply hz
    simp only [mem_union] at hj ⊢
    tauto
  refine ⟨hq,FrozenCoefficients.coprime G hdxy hab ha hb hna hnb hxy,
    FrozenCoefficients.coprime G hdxz hac ha hc hna hnc hxz,
    FrozenCoefficients.coprime G hdyz hbc hb hc hnb hnc hyz,?_⟩
  have hnz := mul_ne_zero (mul_ne_zero ha hb) hc
  obtain ⟨r,hr,ar⟩ := level (A := Ideal.span {a * ∏ j ∈ Tx, z j}) hq hD hnz
    (show b*c ∣ a*b*c from ⟨a,by ac_rfl⟩) hdyz hyz hn (hd.trans (dvd_of_eq (by ac_rfl)))
  obtain ⟨s,hs,as'⟩ := level (A := Ideal.span {b * ∏ j ∈ Ty, z j}) hq hD hnz
    (show a*c ∣ a*b*c from ⟨b,by ac_rfl⟩) hdxz hxz hn (hd.trans (dvd_of_eq (by ac_rfl)))
  obtain ⟨u,hu,au⟩ := level hq hD hnz (show a*b ∣ a*b*c from ⟨c,rfl⟩) hdxy hxy hn hd
  exact ⟨r,s,u,hr,hs,hu,ar,as',au⟩

end FrozenFrame

#print axioms FrozenFrame.level
#print axioms FrozenFrame.frame
