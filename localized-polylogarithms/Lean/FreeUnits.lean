import GlobalSieve
import NumberFieldScreen

/-!
# Moduli formed from frozen coordinates

The small part of a modulus is coprime to every rough label. Each frozen
principal factor is coprime to every free label by separation. A conductor
which divides the combined modulus but fails to divide the small part
must meet a frozen factor, even if its prime powers are not squarefree.
-/
noncomputable section
open NumberField Finset RoughPrime
open scoped Classical

namespace FreeUnits

variable {F : Type} [Field F] [NumberField F] {C J : Type*}
    {D f g : Ideal (𝓞 F)} {T : Finset C} {z : C → 𝓞 F}
    {H W cap X ε : ℝ}

theorem meeting {x : 𝓞 F} (h : ¬ IsCoprime g (Ideal.span {x})) :
    ∃ p : Pr F, g ≤ p.asIdeal ∧ x ∈ p.asIdeal := by
  rw [Ideal.isCoprime_iff_sup_eq] at h
  obtain ⟨M,hM,hle⟩ := Ideal.exists_le_maximal _ h
  have hn := Ring.ne_bot_of_isMaximal_of_not_isField hM (RingOfIntegers.not_isField F)
  obtain ⟨hg,hx⟩ := sup_le_iff.mp hle
  exact ⟨⟨M,hM.isPrime,hn⟩,hg,(Ideal.span_singleton_le_iff_mem _).mp hx⟩

theorem hits (hf : f ∣ D * ∏ j ∈ T, Ideal.span {z j})
    (hgf : g ∣ f) (hgd : ¬g ∣ D) :
    ∃ j ∈ T, ∃ p : Pr F, g ≤ p.asIdeal ∧ z j ∈ p.asIdeal := by
  by_contra h
  have hp : IsCoprime g (∏ j ∈ T, Ideal.span {z j}) := by
    apply IsCoprime.prod_right
    intro j hj
    by_contra hn
    exact h ⟨j,hj,meeting hn⟩
  exact hgd (hp.dvd_of_dvd_mul_right (dvd_trans hgf hf))

theorem coprime_small {x : 𝓞 F} (hD : D ≠ ⊥) (hn : (Ideal.absNorm D : ℝ) ≤ W)
    (hr : rough F W x) : IsCoprime (Ideal.span {x}) D := by
  have hw : 0 < W := lt_of_lt_of_le
    (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp hD))) hn
  have hu := unit_of_rough F hw hD hn hr
  by_contra hbad
  obtain ⟨p,hp,hx⟩ := meeting (g := D) (x := x) (fun h => hbad h.symm)
  have hu' : IsUnit (Ideal.Quotient.mk p.asIdeal x) := hu.map (Ideal.Quotient.factor hp)
  exact hu'.ne_zero (Ideal.Quotient.eq_zero_iff_mem.mpr hx)

variable [Fintype J] {b : Module.Basis J ℤ (𝓞 F)}
    {P : GlobalSieve.Family J C} {S : C → Finset (𝓞 F)} {w : C → 𝓞 F → ℝ}

theorem unit (G : GlobalSieve.Discrete b P H W cap X ε S w)
    (hD : D ≠ ⊥) (hn : (Ideal.absNorm D : ℝ) ≤ W)
    (hz : ∀ j ∈ T, z j ∈ S j) (hf : f ∣ D * ∏ j ∈ T, Ideal.span {z j})
    {i : C} (hi : i ∉ T) {x : 𝓞 F} (hx : x ∈ S i) :
    IsUnit (Ideal.Quotient.mk f x) := by
  have hP : IsCoprime (Ideal.span {x}) (∏ j ∈ T, Ideal.span {z j}) := by
    apply IsCoprime.prod_right
    intro j hj
    exact (Ideal.isCoprime_span_singleton_iff _ _).mpr
      (G.separate i j (fun e => hi (e.symm ▸ hj)) x hx _ (hz j hj))
  have h := (coprime_small hD hn (G.valid i x hx).2.1).mul_right hP
  apply ScreenPrune.quotient_unit
  rw [Ideal.isCoprime_iff_sup_eq]
  exact top_unique ((Ideal.isCoprime_iff_sup_eq.mp h).ge.trans
    (sup_le_sup le_rfl (Ideal.dvd_iff_le.mp hf)))

end FreeUnits

#print axioms FreeUnits.meeting
#print axioms FreeUnits.hits
#print axioms FreeUnits.coprime_small
#print axioms FreeUnits.unit
