import Mathlib

/-!
# Congruence counts on translated integral-basis cubes

For an arbitrary number field and nonzero integral ideal, translating each
class by a coordinatewise reduced representative of the difference embeds
the class on an inner cube into the other class on the full cube. This
gives the absolute discrepancy needed before applying the finite sieve.
-/
noncomputable section
open NumberField Finset
open scoped Classical
namespace TileProgression

variable {F : Type*} [Field F] {J : Type*} [Fintype J]
    (b : Module.Basis J ℤ (𝓞 F)) (z : 𝓞 F) (M : ℕ)

/-- Integral points of a translate of the half-open cube in the basis b. -/
def points : Finset (𝓞 F) :=
  univ.image fun x : J → Fin M => z + b.equivFun.symm (fun i => (x i : ℤ))

theorem card_points : (points b z M).card = M ^ Fintype.card J := by
  have hi : Function.Injective
      (fun x : J → Fin M => z + b.equivFun.symm (fun i => (x i : ℤ))) := by
    intro x y h
    have he := b.equivFun.symm.injective (add_left_cancel h)
    funext i
    apply Fin.ext
    exact_mod_cast congrFun he i
  rw [points, card_image_of_injective _ hi, card_univ, Fintype.card_fun, Fintype.card_fin]

theorem mem_points (x : 𝓞 F) : x ∈ points b z M ↔
    ∀ i, 0 ≤ b.equivFun (x-z) i ∧ b.equivFun (x-z) i < (M : ℤ) := by
  constructor
  · rintro hx
    obtain ⟨u, _, rfl⟩ := mem_image.mp hx
    intro i
    rw [add_sub_cancel_left, LinearEquiv.apply_symm_apply]
    exact ⟨Nat.cast_nonneg _, by exact_mod_cast (u i).isLt⟩
  · intro hx
    let u : J → Fin M := fun i => ⟨(b.equivFun (x-z) i).toNat, by
      have := hx i
      omega⟩
    have hu : (fun i => (u i : ℤ)) = b.equivFun (x-z) := by
      funext i
      exact Int.toNat_of_nonneg (hx i).1
    refine mem_image.mpr ⟨u, mem_univ _, ?_⟩
    rw [hu, LinearEquiv.symm_apply_apply, add_sub_cancel]

theorem mono {m : ℕ} (hm : m ≤ M) : points b z m ⊆ points b z M := by
  intro x hx
  rw [mem_points] at hx ⊢
  intro i
  exact ⟨(hx i).1, (hx i).2.trans_le (by exact_mod_cast hm)⟩

theorem shift {x y : 𝓞 F} {n : ℕ}
    (hx : x ∈ points b z (M - n)) (hy : y ∈ points b 0 n) :
    x + y ∈ points b z M := by
  rw [mem_points] at hx hy ⊢
  simp only [sub_zero] at hy
  intro i
  rw [show x+y-z = x-z+y by abel, map_add, Pi.add_apply]
  have := hx i
  have := hy i
  omega

variable [NumberField F]

/-- Every class has a representative in the cube of side equal to the norm. -/
theorem representative (I : Ideal (𝓞 F)) (hI : I ≠ ⊥) (a : 𝓞 F ⧸ I) :
    ∃ y ∈ points b 0 (Ideal.absNorm I), Ideal.Quotient.mk I y = a := by
  obtain ⟨w, rfl⟩ := Ideal.Quotient.mk_surjective a
  have hn : 0 < (Ideal.absNorm I : ℤ) := by
    exact_mod_cast Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp hI)
  let s : J → ℤ := fun i => b.equivFun w i % (Ideal.absNorm I : ℤ)
  refine ⟨b.equivFun.symm s, ?_, ?_⟩
  · rw [mem_points, sub_zero, LinearEquiv.apply_symm_apply]
    exact fun i => ⟨Int.emod_nonneg _ hn.ne', Int.emod_lt_of_pos _ hn⟩
  · apply Ideal.Quotient.eq.mpr
    rw [Module.Basis.equivFun_symm_apply]
    suffices (∑ i, s i • b i) - (∑ i, b.repr w i • b i) ∈ I by
      rwa [b.sum_repr] at this
    rw [← Finset.sum_sub_distrib]
    apply I.sum_mem
    intro i _
    simp only [s, Module.Basis.equivFun_apply, Int.emod_def, zsmul_eq_mul]
    push_cast
    rw [sub_mul, sub_right_comm, sub_self, zero_sub, mul_assoc]
    exact I.neg_mem (I.mul_mem_right _ (Ideal.absNorm_mem I))

/-- Comparing any two classes by an injection on the interior cube.
This form also handles the case where the modulus exceeds the side. -/
theorem compare (I : Ideal (𝓞 F)) (hI : I ≠ ⊥)
    (a c : 𝓞 F ⧸ I) :
    ((points b z M).filter (fun x => Ideal.Quotient.mk I x = a)).card +
      (M - Ideal.absNorm I) ^ Fintype.card J ≤
    ((points b z M).filter (fun x => Ideal.Quotient.mk I x = c)).card +
      M ^ Fintype.card J := by
  obtain ⟨y,hy,he⟩ := representative b I hI (c-a)
  let p := fun x => Ideal.Quotient.mk I x = a
  let q := fun x => Ideal.Quotient.mk I x = c
  let S := points b z (M - Ideal.absNorm I)
  let T := points b z M
  have hi : (S.filter p).card ≤ (T.filter q).card := by
    apply card_le_card_of_injOn (fun x => x+y) _ (add_left_injective y).injOn
    intro x hx
    have h := mem_filter.mp hx
    refine mem_filter.mpr ⟨shift b z M h.1 hy, ?_⟩
    show Ideal.Quotient.mk I (x+y) = c
    change Ideal.Quotient.mk I x + Ideal.Quotient.mk I y = c
    rw [he, show Ideal.Quotient.mk I x = a from h.2, add_sub_cancel]
  have hs : S ⊆ T := mono b z M (Nat.sub_le _ _)
  have hj := card_le_card (filter_subset_filter (fun x => ¬ p x) hs)
  have hS := filter_card_add_filter_neg_card_eq_card (s := S) p
  have hT := filter_card_add_filter_neg_card_eq_card (s := T) p
  rw [← card_points b z, ← card_points b z M]
  change (T.filter p).card + S.card ≤ (T.filter q).card + T.card
  omega

/-- A relative volume estimate for the shell removed by the translation. -/
theorem shell (hM : 0 < M) (n d : ℕ) :
    1 - ((↑(M - n) : ℝ) / M) ^ d ≤ (d : ℝ) * n / M := by
  have hm : (0 : ℝ) < M := by exact_mod_cast hM
  have hp : -2 ≤ (↑(M - n) : ℝ) / M - 1 := by
    have : 0 ≤ (↑(M - n) : ℝ) / M := by positivity
    linarith
  have hw := one_add_mul_le_pow hp d
  rw [add_sub_cancel] at hw
  have h : -(n : ℝ)/M ≤ (↑(M - n) : ℝ) / M - 1 := by
    rw [le_sub_iff_add_le, ← div_self hm.ne', ← add_div]
    apply div_le_div_of_nonneg_right _ hm.le
    rw [neg_add_eq_sub]
    exact sub_le_iff_le_add.mpr (by exact_mod_cast (show M ≤ M - n + n by omega))
  have ht := mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α := ℝ) d)
  rw [← mul_div_assoc, mul_neg, neg_div] at ht
  linarith



private theorem average {κ : Type*} [Fintype κ] (a : κ) (C : κ → ℝ) (B : ℝ)
    (h : ∀ i j, C i - C j ≤ B) (hc : ∑ i, C i = 1) :
    |C a - 1 / Fintype.card κ| ≤ B := by
  letI : Nonempty κ := ⟨a⟩
  have hp : 0 < (Fintype.card κ : ℝ) := by positivity
  have h₁ := sum_le_sum (s := univ) (fun i _ => h a i)
  have h₂ := sum_le_sum (s := univ) (fun i _ => h i a)
  simp only [sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, hc] at h₁ h₂
  rw [abs_le, le_sub_iff_add_le, ← le_sub_iff_add_le', div_le_iff₀ hp,
      sub_le_iff_le_add', ← sub_le_iff_le_add, le_div_iff₀ hp]
  constructor <;> linarith

/-- Discrepancy in one congruence class. The estimate holds at every
translate, and no comparison between the modulus and M is required. -/
theorem discrepancy (hM : 0 < M) (I : Ideal (𝓞 F)) (hI : I ≠ ⊥) (v : 𝓞 F ⧸ I) :
    |(((points b z M).filter (fun x => Ideal.Quotient.mk I x = v)).card : ℝ) /
      (M:ℝ)^Fintype.card J - 1 / (Ideal.absNorm I : ℝ)| ≤
      (Fintype.card J : ℝ) * Ideal.absNorm I / M := by
  have hN := mt Ideal.absNorm_eq_zero_iff.mp hI
  letI : Finite (𝓞 F ⧸ I) := (Ideal.absNorm_ne_zero_iff I).mp hN
  letI := Fintype.ofFinite (𝓞 F ⧸ I)
  have hcard : Fintype.card (𝓞 F ⧸ I) = Ideal.absNorm I :=
    Nat.card_eq_fintype_card.symm
  let C := fun a : 𝓞 F ⧸ I =>
    ((points b z M).filter (fun x => Ideal.Quotient.mk I x = a)).card
  let d := Fintype.card J
  have hm : 0 < (M : ℝ) ^ d := by positivity
  have hc : ∑ a, (C a : ℝ) / (M : ℝ) ^ d = 1 := by
    have h : ∑ a, C a = M ^ d := by
      refine Eq.trans ?_ (card_points b z M)
      exact (card_eq_sum_card_fiberwise (s := points b z M) (f := Ideal.Quotient.mk I)
        (t := univ) (fun _ _ => mem_univ _)).symm
    rw [← sum_div, ← Nat.cast_sum, h, Nat.cast_pow, div_self hm.ne']
  have h (i j : 𝓞 F ⧸ I) : (C i : ℝ) / (M:ℝ)^d - (C j : ℝ) / (M:ℝ)^d ≤
      (d : ℝ) * Ideal.absNorm I / M := by
    refine le_trans ?_ (shell M hM (Ideal.absNorm I) d)
    have h' : (C i : ℝ) + (↑(M - Ideal.absNorm I) : ℝ)^d ≤
        (C j : ℝ) + (M : ℝ)^d := by
      exact_mod_cast compare b z M I hI i j
    rw [div_pow, ← sub_div, ← div_self hm.ne', ← sub_div]
    exact div_le_div_of_nonneg_right (by linarith) hm.le
  simpa only [hcard] using average v _ _ h hc

/-- A prescribed residue and simultaneous divisibility by a coprime
ideal are exactly a single class modulo the product. -/
theorem intersection (hM : 0 < M) (q I : Ideal (𝓞 F)) (hq : q ≠ ⊥) (hI : I ≠ ⊥)
    (hcop : IsCoprime q I) (v : 𝓞 F ⧸ q) :
    |(((points b z M).filter (fun x => Ideal.Quotient.mk q x = v ∧ x ∈ I)).card : ℝ) /
      (M:ℝ)^Fintype.card J - 1 / ((Ideal.absNorm q : ℝ) * Ideal.absNorm I)| ≤
      (Fintype.card J : ℝ) * ((Ideal.absNorm q : ℝ) * Ideal.absNorm I) / M := by
  let e := Ideal.quotientMulEquivQuotientProd q I hcop
  have hv (x : 𝓞 F) :
      Ideal.Quotient.mk (q*I) x = e.symm (v, 0) ↔ Ideal.Quotient.mk q x = v ∧ x ∈ I := by
    rw [← e.injective.eq_iff, e.apply_symm_apply, Prod.ext_iff]
    change Ideal.Quotient.mk q x = v ∧ Ideal.Quotient.mk I x = 0 ↔ _
    rw [Ideal.Quotient.eq_zero_iff_mem]
  have hprod : q*I ≠ ⊥ := mul_ne_zero hq hI
  have h := discrepancy b z M hM (q*I) hprod (e.symm (v, 0))
  simpa only [hv, map_mul, Nat.cast_mul] using h

end TileProgression
#print axioms TileProgression.card_points
#print axioms TileProgression.mem_points
#print axioms TileProgression.representative
#print axioms TileProgression.compare
#print axioms TileProgression.shell
#print axioms TileProgression.discrepancy
#print axioms TileProgression.intersection
