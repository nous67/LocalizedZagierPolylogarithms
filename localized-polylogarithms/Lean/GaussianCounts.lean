import Mathlib

/-!
# Counting ideals of given norm by prescribed factors

Multiplication by a fixed nonzero ideal parametrizes the ideals of
norm n that it divides. For two distinct ideals of the same prime
norm, inclusion-exclusion counts their union with the product ideal
as the common divisibility condition. Both counting formulas also
hold for n = 0, so the nonvanishing hypotheses used in recurrences
can be discarded here.
-/
noncomputable section
open NumberField Ideal
namespace ZagierGaussian
variable (K : Type) [Field K] [NumberField K]

def count (n : ℕ) : ℕ := Nat.card {I : Ideal (𝓞 K) // absNorm I = n}

theorem count_one : count K 1 = 1 := by
  change {I : Ideal (𝓞 K) | absNorm I = 1}.ncard = 1
  simp only [absNorm_eq_one_iff, Set.setOf_eq_eq_singleton, Set.ncard_singleton]

private def factors (P : Ideal (𝓞 K)) (n : ℕ) : Set (Ideal (𝓞 K)) :=
  {I | absNorm I = n ∧ P ∣ I}

private theorem factors_finite (P : Ideal (𝓞 K)) (n : ℕ) :
    (factors K P n).Finite :=
  (Ideal.finite_setOf_absNorm_eq n).subset fun _ h => h.1

private theorem factors_count (P : Ideal (𝓞 K)) (n : ℕ) (hp : absNorm P ≠ 0) :
    (factors K P n).ncard = if absNorm P ∣ n then count K (n / absNorm P) else 0 := by
  have hP : P ≠ 0 := fun h => hp (by rw [h,map_zero])
  split_ifs with hd
  · have he : factors K P n =
        (fun J => P * J) '' {J : Ideal (𝓞 K) | absNorm J = n / absNorm P} := by
      ext I
      constructor
      · rintro ⟨hi,J,rfl⟩
        refine ⟨J,?_,rfl⟩
        change absNorm J = n / absNorm P
        rw [← hi,map_mul,Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hp)]
      · rintro ⟨J,hJ,rfl⟩
        change absNorm J = n / absNorm P at hJ
        exact ⟨by rw [map_mul,hJ,Nat.mul_div_cancel' hd],dvd_mul_right P J⟩
    rw [he]
    exact Set.ncard_image_of_injective _ (fun _ _ h => mul_left_cancel₀ hP h)
  · have he : factors K P n = ∅ := by
      apply Set.eq_empty_of_forall_notMem
      rintro I ⟨hi,hdiv⟩
      exact hd (hi ▸ map_dvd absNorm hdiv)
    rw [he,Set.ncard_empty]

theorem count_single (P : Ideal (𝓞 K)) (n : ℕ) (_hn : n ≠ 0)
    (hd : ∀ I : Ideal (𝓞 K), absNorm I = n → P ∣ I) (hp : absNorm P ≠ 0) :
    count K n = if absNorm P ∣ n then count K (n / absNorm P) else 0 := by
  have he : {I : Ideal (𝓞 K) | absNorm I = n} = factors K P n := by
    ext I
    exact ⟨fun hi => ⟨hi,hd I hi⟩,fun hi => hi.1⟩
  change {I : Ideal (𝓞 K) | absNorm I = n}.ncard = _
  rw [he,factors_count K P n hp]

private theorem factors_inter (P Q : Ideal (𝓞 K)) (p n : ℕ) (hp : p.Prime)
    (hP : absNorm P = p) (hQ : absNorm Q = p) (hne : P ≠ Q) :
    factors K P n ∩ factors K Q n = factors K (P*Q) n := by
  have primeQ : Prime Q := UniqueFactorizationMonoid.irreducible_iff_prime.mp
    (Ideal.irreducible_of_irreducible_absNorm (hQ.symm ▸ hp))
  have hnd : ¬ Q ∣ P := by
    rintro ⟨J,rfl⟩
    rw [map_mul,hQ] at hP
    have hJ : absNorm J = 1 :=
      mul_left_cancel₀ hp.ne_zero (hP.trans (mul_one p).symm)
    rw [absNorm_eq_one_iff,← Ideal.one_eq_top] at hJ
    exact hne (by rw [hJ,mul_one])
  ext I
  constructor
  · rintro ⟨⟨hi,J,rfl⟩,_,h⟩
    exact ⟨hi,mul_dvd_mul_left P ((primeQ.dvd_or_dvd h).resolve_left hnd)⟩
  · rintro ⟨hi,h⟩
    exact ⟨⟨hi,(dvd_mul_right P Q).trans h⟩,hi,(dvd_mul_left Q P).trans h⟩

theorem count_double (P Q : Ideal (𝓞 K)) (p n : ℕ) (_hn : n ≠ 0) (hp : p.Prime)
    (hd : p ∣ n) (hP : absNorm P = p) (hQ : absNorm Q = p) (hne : P ≠ Q)
    (hc : ∀ I : Ideal (𝓞 K), absNorm I = n → P ∣ I ∨ Q ∣ I) :
    count K n + (if p^2 ∣ n then count K (n / p^2) else 0) = 2 * count K (n / p) := by
  have hu : factors K P n ∪ factors K Q n = {I : Ideal (𝓞 K) | absNorm I = n} := by
    ext I
    constructor
    · exact fun h => h.elim And.left And.left
    · intro hi
      exact (hc I hi).imp (fun h => ⟨hi,h⟩) (fun h => ⟨hi,h⟩)
  have hP0 : absNorm P ≠ 0 := hP ▸ hp.ne_zero
  have hQ0 : absNorm Q ≠ 0 := hQ ▸ hp.ne_zero
  have hPQ : absNorm (P*Q) ≠ 0 := by rw [map_mul]; exact mul_ne_zero hP0 hQ0
  have h := Set.ncard_union_add_ncard_inter _ _
    (factors_finite K P n) (factors_finite K Q n)
  rw [hu,factors_inter K P Q p n hp hP hQ hne,factors_count K (P*Q) n hPQ,
    factors_count K P n hP0,factors_count K Q n hQ0,map_mul,hP,hQ,← sq,
    if_pos hd,← two_mul] at h
  exact h

end ZagierGaussian
#print axioms ZagierGaussian.count_one
#print axioms ZagierGaussian.count_single
#print axioms ZagierGaussian.count_double
