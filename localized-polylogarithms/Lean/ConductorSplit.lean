import FrozenLaws

/-!
# Three reduced additive conductors over a number field

The sum of two integral ideals is their gcd for divisibility. Pairwise
coprimality lets us factor all three gcd ideals out of a common level.
The reduced level for each multiplier has the defining annihilation
property, including when a prime occurs with higher multiplicity.
-/
noncomputable section
open NumberField Finset
open scoped Classical

namespace ConductorSplit

variable {F : Type} [Field F] [NumberField F] {q A B C D : Ideal (𝓞 F)}

structure Split (q A B C D : Ideal (𝓞 F)) : Prop where
  ne : D ≠ ⊥
  eq : q = D * (q ⊔ A) * (q ⊔ B) * (q ⊔ C)
  eqA : q = (q ⊔ A) * (D * (q ⊔ B) * (q ⊔ C))
  eqB : q = (q ⊔ B) * (D * (q ⊔ A) * (q ⊔ C))
  eqC : q = (q ⊔ C) * (D * (q ⊔ A) * (q ⊔ B))
  norm : Ideal.absNorm q = Ideal.absNorm D * Ideal.absNorm (q ⊔ A) *
    Ideal.absNorm (q ⊔ B) * Ideal.absNorm (q ⊔ C)
  normA : Ideal.absNorm q = Ideal.absNorm (q ⊔ A) * Ideal.absNorm (D * (q ⊔ B) * (q ⊔ C))
  normB : Ideal.absNorm q = Ideal.absNorm (q ⊔ B) * Ideal.absNorm (D * (q ⊔ A) * (q ⊔ C))
  normC : Ideal.absNorm q = Ideal.absNorm (q ⊔ C) * Ideal.absNorm (D * (q ⊔ A) * (q ⊔ B))

theorem split (hq : q ≠ ⊥) (hab : IsCoprime A B) (hac : IsCoprime A C) (hbc : IsCoprime B C) :
    ∃ D, Split q A B C D := by
  have left (I : Ideal (𝓞 F)) : q ⊔ I ∣ q := Ideal.dvd_iff_le.mpr le_sup_left
  have right (I : Ideal (𝓞 F)) : q ⊔ I ∣ I := Ideal.dvd_iff_le.mpr le_sup_right
  have hab' := IsCoprime.mono (right A) (right B) hab
  have hac' := IsCoprime.mono (right A) (right C) hac
  have hbc' := IsCoprime.mono (right B) (right C) hbc
  obtain ⟨D,h⟩ := (hac'.mul_left hbc').mul_dvd (hab'.mul_dvd (left A) (left B)) (left C)
  have hD : D ≠ ⊥ := ne_zero_of_dvd_ne_zero hq ⟨_,h.trans (mul_comm _ _)⟩
  have h0 : q = D * (q ⊔ A) * (q ⊔ B) * (q ⊔ C) := h.trans (by ac_rfl)
  have hA : q = (q ⊔ A) * (D * (q ⊔ B) * (q ⊔ C)) := h.trans (by ac_rfl)
  have hB : q = (q ⊔ B) * (D * (q ⊔ A) * (q ⊔ C)) := h.trans (by ac_rfl)
  have hC : q = (q ⊔ C) * (D * (q ⊔ A) * (q ⊔ B)) := h.trans (by ac_rfl)
  refine ⟨D,hD,h0,hA,hB,hC,?_,?_,?_,?_⟩
  · simpa only [map_mul] using congrArg Ideal.absNorm h0
  · exact (congrArg Ideal.absNorm hA).trans (map_mul _ _ _)
  · exact (congrArg Ideal.absNorm hB).trans (map_mul _ _ _)
  · exact (congrArg Ideal.absNorm hC).trans (map_mul _ _ _)

/-- The two other reduced levels retain every common divisor. -/
theorem shared {p : Ideal (𝓞 F)} (D B C : Ideal (𝓞 F)) (hp : p ∣ q) (ha : p ∣ A) :
    p ∣ D * (q ⊔ A) * (q ⊔ C) ∧ p ∣ D * (q ⊔ A) * (q ⊔ B) := by
  have hd : p ∣ q ⊔ A := Ideal.dvd_iff_le.mpr
    (sup_le (Ideal.dvd_iff_le.mp hp) (Ideal.dvd_iff_le.mp ha))
  exact ⟨dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hd _) _,
    dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hd _) _⟩

/-- This characterizes the exact conductor after multiplying by a coefficient. -/
theorem reduced {R I : Ideal (𝓞 F)} (hq : q ≠ ⊥) (he : q = (q ⊔ A) * R) :
    I * A ≤ q ↔ I ≤ R := by
  have hn : q ⊔ A ≠ 0 := ne_zero_of_dvd_ne_zero hq (Ideal.dvd_iff_le.mpr le_sup_left)
  have hi : I * A ≤ q ↔ (q ⊔ A) * I ≤ q := by
    rw [mul_comm (q ⊔ A),Ideal.mul_sup,sup_le_iff]
    exact ⟨fun h => ⟨Ideal.mul_le_left,h⟩,fun h => h.2⟩
  rw [hi, ← Ideal.dvd_iff_le, ← Ideal.dvd_iff_le]
  constructor
  · rintro ⟨J,hJ⟩
    refine ⟨J,mul_left_cancel₀ hn ?_⟩
    exact hJ.trans ((congrArg (fun x => x * J) he).trans (mul_assoc _ _ _))
  · exact fun h => dvd_trans (dvd_of_eq he) (mul_dvd_mul_left _ h)

theorem reduced_mem {R : Ideal (𝓞 F)} {a v : 𝓞 F} (hq : q ≠ ⊥)
    (he : q = (q ⊔ Ideal.span {a}) * R) : v * a ∈ q ↔ v ∈ R := by
  simpa only [Ideal.span_singleton_mul_span_singleton, Ideal.span_singleton_le_iff_mem]
    using (reduced (I := Ideal.span {v}) hq he)

variable {ι : Type*} {T U : Finset ι} {z : ι → 𝓞 F} {b c : Ideal (𝓞 F)}

theorem divides (q D : Ideal (𝓞 F)) (hdis : Disjoint T U)
    (hb : B = b * ∏ j ∈ T, Ideal.span {z j}) (hc : C = c * ∏ j ∈ U, Ideal.span {z j}) :
    D * (q ⊔ B) * (q ⊔ C) ∣ D * b * c * ∏ j ∈ T ∪ U, Ideal.span {z j} := by
  have hB : q ⊔ B ∣ B := Ideal.dvd_iff_le.mpr le_sup_right
  have hC : q ⊔ C ∣ C := Ideal.dvd_iff_le.mpr le_sup_right
  refine dvd_trans (mul_dvd_mul (mul_dvd_mul_left D hB) hC) (dvd_of_eq ?_)
  rw [prod_union hdis,hb,hc]
  ac_rfl

theorem allowed (q : Ideal (𝓞 F)) {S : ι → Finset (𝓞 F)} {X : ℝ}
    (hdis : Disjoint T U) (hb : B = b * ∏ j ∈ T, Ideal.span {z j})
    (hc : C = c * ∏ j ∈ U, Ideal.span {z j})
    (hD : D * b * c ≠ ⊥) (hn : (Ideal.absNorm (D * b * c) : ℝ) ≤ X)
    (hz : ∀ j ∈ T ∪ U, z j ∈ S j) :
    FrozenLaws.Allowed F S X (T ∪ U) (D * (q ⊔ B) * (q ⊔ C)) :=
  ⟨_,z,hD,hn,hz,divides q D hdis hb hc⟩

end ConductorSplit

#print axioms ConductorSplit.split
#print axioms ConductorSplit.shared
#print axioms ConductorSplit.reduced
#print axioms ConductorSplit.reduced_mem
#print axioms ConductorSplit.divides
#print axioms ConductorSplit.allowed
