import GlobalSieve
import PrimitiveOrthogonality

/-!
# Cancellation at small moduli

Summing against a nontrivial multiplicative character removes the common
main term of all unit classes. Nonunits can be retained in the alphabet
because every such character vanishes on them.
-/
noncomputable section
open NumberField Finset GlobalSieve
open scoped Classical

namespace SmallMode

/-- A single value m approximates the mass in each unit class. Its
magnitude and the masses of the nonunit classes never enter the error. -/
theorem weighted {Y R : Type*} [CommRing R] [Fintype R] [DecidableEq R]
    (S : Finset Y) (w : Y → ℝ) (q : Y → R) (χ : MulChar R ℂ) (hχ : χ ≠ 1)
    {m ε : ℝ} (h : ∀ v : R, IsUnit v → |(∑ x ∈ S with q x = v, w x) - m| ≤ ε) :
    ‖∑ x ∈ S, (w x : ℂ) * χ (q x)‖ ≤ (Fintype.card R : ℝ) * ε := by
  have he : 0 ≤ ε := (abs_nonneg _).trans (h 1 isUnit_one)
  let c (v : R) := ∑ x ∈ S with q x = v, w x
  have hc : (∑ x ∈ S, (w x : ℂ) * χ (q x)) = ∑ v, (c v : ℂ) * χ v := by
    rw [← sum_fiberwise S q]
    refine sum_congr rfl fun v _ => ?_
    rw [show c v = _ from rfl, Complex.ofReal_sum, sum_mul]
    exact sum_congr rfl fun x hx => by rw [(mem_filter.mp hx).2]
  have hz : ∑ v : R, (m : ℂ) * χ v = 0 := by
    rw [← mul_sum, MulChar.sum_eq_zero_of_ne_one hχ, mul_zero]
  rw [hc, ← sub_zero (∑ v, (c v : ℂ) * χ v), ← hz, ← sum_sub_distrib]
  have hb (v : R) (_ : v ∈ univ) : ‖(c v : ℂ) * χ v - (m : ℂ) * χ v‖ ≤ ε := by
    by_cases hv : IsUnit v
    · rw [← sub_mul, norm_mul, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      exact (mul_le_of_le_one_right (abs_nonneg _) (PrimitiveOrthogonality.norm_le_one χ v)).trans
        (h v hv)
    · simpa only [χ.map_nonunit hv, mul_zero, sub_zero, norm_zero] using he
  simpa only [sum_const, card_univ, nsmul_eq_mul] using norm_sum_le_of_le univ hb

variable {F : Type} [Field F] [NumberField F] {J C : Type*} [Fintype J]
    {b : Module.Basis J ℤ (𝓞 F)} {P : Family J C}
    {H W cap X ε : ℝ} {S : C → Finset (𝓞 F)} {w : C → 𝓞 F → ℝ}

theorem bound (G : Discrete b P H W cap X ε S w)
    (j : C) (g : Ideal (𝓞 F)) (hg : g ≠ ⊥) (hn : (Ideal.absNorm g : ℝ) ≤ X)
    (χ : MulChar (𝓞 F ⧸ g) ℂ) (hχ : χ ≠ 1)
    (A : Set (J → ℝ)) (hA : MeasurableSet A) {l r : J → ℝ} (hbox : BoxLoss.Rectangle A l r) :
    ‖∑ y ∈ S j with AmbientTile.scaled b H y ∈ A,
      (w j y : ℂ) * χ (Ideal.Quotient.mk g y)‖ ≤ X * ε := by
  letI : Finite (𝓞 F ⧸ g) := (Ideal.absNorm_ne_zero_iff g).mp (mt Ideal.absNorm_eq_zero_iff.mp hg)
  letI := Fintype.ofFinite (𝓞 F ⧸ g)
  let T := (S j).filter fun y => AmbientTile.scaled b H y ∈ A
  let m := 1 / (Nat.card (𝓞 F ⧸ g)ˣ : ℝ) * (P.μ j).real A
  have h (v : 𝓞 F ⧸ g) (hv : IsUnit v) :
      |(∑ x ∈ T with Ideal.Quotient.mk g x = v, w j x) - m| ≤ ε := by
    simpa only [T, m, filter_filter, and_comm] using G.bound j g hg hn v hv A hA l r hbox
  have he := (abs_nonneg _).trans (h 1 isUnit_one)
  have hc : Fintype.card (𝓞 F ⧸ g) = Ideal.absNorm g := Nat.card_eq_fintype_card.symm
  exact (weighted T (w j) (Ideal.Quotient.mk g) χ hχ h).trans
    (mul_le_mul_of_nonneg_right (by rwa [hc]) he)

private theorem ends {Y : Type*} (T : Finset Y) (u : Y → ℝ)
    (R : Set ℝ) (hR : R.OrdConnected) :
    ∃ l r : ℝ, ∀ y ∈ T, u y ∈ R ↔ l ≤ u y ∧ u y ≤ r := by
  let V := (T.image u).filter (fun x => x ∈ R)
  by_cases h : V.Nonempty
  · refine ⟨V.min' h, V.max' h, fun y hy => ?_⟩
    constructor
    · intro hu
      have he : u y ∈ V := mem_filter.mpr ⟨mem_image_of_mem u hy,hu⟩
      exact ⟨min'_le V _ he, le_max' V _ he⟩
    · exact fun hu => hR.out (mem_filter.mp (min'_mem V h)).2
        (mem_filter.mp (max'_mem V h)).2 hu
  · refine ⟨1,0,fun y hy => ?_⟩
    exact ⟨fun hu => (h ⟨u y, mem_filter.mpr ⟨mem_image_of_mem u hy,hu⟩⟩).elim,
      fun hu => (not_le.mpr zero_lt_one (hu.1.trans hu.2)).elim⟩

/-- On a finite support, every product of intervals has a closed
representative. The endpoints can depend on the support. -/
theorem closed_box {Y : Type*} (T : Finset Y) (z : Y → J → ℝ)
    (R : J → Set ℝ) (hR : ∀ l, (R l).OrdConnected) :
    ∃ l r : J → ℝ,
      (T.filter fun y => ∀ j, z y j ∈ R j) = T.filter fun y => z y ∈ Set.Icc l r := by
  choose l r h using fun i => ends T (fun y => z y i) (R i) (hR i)
  refine ⟨l,r,filter_congr fun y hy => ?_⟩
  exact ⟨fun hu => ⟨fun i => ((h i y hy).mp (hu i)).1,
    fun i => ((h i y hy).mp (hu i)).2⟩,
    fun hu i => (h i y hy).mpr ⟨hu.1 i,hu.2 i⟩⟩

/-- The exact rectangle convention used for screened conductors. -/
theorem box (G : Discrete b P H W cap X ε S w)
    (j : C) (g : Ideal (𝓞 F)) (hg : g ≠ ⊥) (hn : (Ideal.absNorm g : ℝ) ≤ X)
    (χ : MulChar (𝓞 F ⧸ g) ℂ) (hχ : χ ≠ 1)
    (R : J → Set ℝ) (hR : ∀ l, (R l).OrdConnected) :
    ‖∑ y ∈ S j with ∀ l, AmbientTile.scaled b H y l ∈ R l,
      (w j y : ℂ) * χ (Ideal.Quotient.mk g y)‖ ≤ X * ε := by
  obtain ⟨l,r,he⟩ := closed_box (S j) (AmbientTile.scaled b H) R hR
  have hd : BoxLoss.Rectangle (Set.Icc l r) l r := by
    refine ⟨Set.Subset.rfl, ?_⟩
    intro x hx
    have h := Set.mem_univ_pi.mp hx
    exact ⟨fun i => (h i).1.le, fun i => (h i).2.le⟩
  rw [he]
  convert bound G j g hg hn χ hχ (Set.Icc l r) measurableSet_Icc hd using 1
  congr 4

end SmallMode
#print axioms SmallMode.weighted
#print axioms SmallMode.bound
#print axioms SmallMode.closed_box
#print axioms SmallMode.box
