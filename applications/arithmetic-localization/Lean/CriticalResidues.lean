import RootSeparation
import UnitRatio

/-! Quantitative root count for the stationary polynomial in §4.
No local uniformizer, choice of representatives or fraction field
appears in the result. -/
noncomputable section
open Polynomial IsDedekindDomain Finset
open scoped Classical
set_option maxHeartbeats 1800000
namespace ArithmeticLocalization.PrimePower
variable {R : Type*} [CommRing R] [IsDedekindDomain R] (p : HeightOneSpectrum R)

theorem classes {k a m D : ℕ} (P : R[X]) (hP : P.natDegree ≤ D)
    (hm : D*k + a ≤ m) (hn : P.eval 0 ∉ p.asIdeal^a)
    (s : Finset (R ⧸ (p.asIdeal^(k+1))))
    (h : ∀ x ∈ s, ∃ y : R, Ideal.Quotient.mk _ y = x ∧ P.eval y ∈ p.asIdeal^m) :
    s.card ≤ D := by
  choose v hv using (show ∀ x, ∃ y : R, x ∈ s →
      Ideal.Quotient.mk _ y = x ∧ P.eval y ∈ p.asIdeal^m from by
    intro x
    by_cases hx : x ∈ s
    · obtain ⟨y,hy⟩ := h x hx
      exact ⟨y,fun _ => hy⟩
    exact ⟨0, fun hh => (hx hh).elim⟩)
  by_contra! hd
  apply hn
  refine force p v (k := k) ?_ hd P hP
    (fun i hi => Ideal.pow_le_pow_right hm (hv i hi).2) 0
  intro i hi j hj hij he
  exact hij ((hv i hi).1.symm.trans ((Ideal.Quotient.eq.mpr he).trans (hv j hj).1))

open NumberField
variable {F : Type} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F))

theorem fraction {r k a m D : ℕ} (P : (𝓞 F)[X]) (hP : P.natDegree ≤ D)
    (hm : D*k + a ≤ m) (hn : P.eval 0 ∉ v.asIdeal^a)
    (hr : k+1 ≤ r) [Fintype (𝓞 F ⧸ (v.asIdeal^r))]
    (s : Finset (𝓞 F ⧸ (v.asIdeal^r)))
    (h : ∀ x ∈ s, ∃ y : 𝓞 F, Ideal.Quotient.mk _ y = x ∧ P.eval y ∈ v.asIdeal^m) :
    s.card * (Ideal.absNorm v.asIdeal)^(k+1) ≤ D * (Ideal.absNorm v.asIdeal)^r := by
  let I := v.asIdeal^r
  let J := v.asIdeal^(k+1)
  have hj : I ≤ J := Ideal.pow_le_pow_right hr
  let f := Ideal.Quotient.factor hj
  have hs : (s.image f).card ≤ D := by
    apply classes v P hP hm hn
    intro x hx
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
    obtain ⟨y,rfl,hy⟩ := h z hz
    exact ⟨y,(Ideal.Quotient.factor_mk hj y).symm,hy⟩
  have hf (x) : (s.filter fun z => f z = x).card * Ideal.absNorm J ≤ Ideal.absNorm I := by
    refine le_trans (Nat.mul_le_mul_right _ (card_le_card ?_)) (UnitRatio.fiber hj x).le
    exact fun z hz => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hz).2⟩
  have hh := sum_le_sum (s := s.image f) fun x _ => hf x
  rw [← sum_mul, ← card_eq_sum_card_fiberwise (fun z hz => mem_image_of_mem f hz),
    sum_const, smul_eq_mul] at hh
  have ht := hh.trans (Nat.mul_le_mul_right _ hs)
  simpa only [I,J,map_pow] using ht

end ArithmeticLocalization.PrimePower
#print axioms ArithmeticLocalization.PrimePower.classes
#print axioms ArithmeticLocalization.PrimePower.fraction
