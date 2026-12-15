import ModeLift
import FreeUnits
import SmallMode
import ScreenedLaws

/-!
# Arbitrary unit characters at divisors of the frozen product

The conductor may contain prime powers shared by several parts of a
modulus. Divisibility by the small ideal is the only case distinction.
-/
noncomputable section
open NumberField Finset UnitMixing NumberFieldScreen GlobalSieve
open scoped Classical
namespace FreeCancellation

variable {F : Type} [Field F] [NumberField F] {C J : Type*} [Fintype J]
  {b : Module.Basis J ℤ (𝓞 F)} {P : Family J C} {H W cap X ε Y δ : ℝ}
  {S : C → Finset (𝓞 F)} {w : C → 𝓞 F → ℝ} {T : Finset C} {z : C → 𝓞 F}
  {D f : Ideal (𝓞 F)} {i : C}

def Tests (b : Module.Basis J ℤ (𝓞 F)) (H δ : ℝ) (S : C → Finset (𝓞 F))
    (w : C → 𝓞 F → ℝ) (i : C) (f : Ideal (𝓞 F)) : Prop :=
  (∀ x ∈ S i, IsUnit (Ideal.Quotient.mk f x)) ∧
    ∀ ξ : Mode (𝓞 F ⧸ f)ˣ, ξ ≠ 0 → ∀ R : J → Set ℝ, (∀ j, (R j).OrdConnected) →
      ‖∑ y ∈ S i with ∀ j, AmbientTile.scaled b H y j ∈ R j,
        (w i y : ℂ) * ModeLift.ofMode ξ (Ideal.Quotient.mk f y)‖ ≤ δ

theorem bound (G : GlobalSieve.Discrete b P H W cap X ε S w)
    (h : Cancellation (AmbientTile.scaled b H) Y δ S w) (hsmall : X * ε ≤ δ)
    (hx : X ≤ W) (hD : D ≠ ⊥) (hn : (Ideal.absNorm D : ℝ) ≤ X)
    (hz : ∀ j ∈ T, z j ∈ S j) (hf : f ∣ D * ∏ j ∈ T, Ideal.span {z j})
    (hf0 : f ≠ ⊥) (hsize : (Ideal.absNorm f : ℝ) ≤ Y) (hi : i ∉ T) :
    Tests b H δ S w i f := by
  have hu (x) (hxi : x ∈ S i) := FreeUnits.unit G hD (hn.trans hx) hz hf hi hxi
  refine ⟨hu, ?_⟩
  intro ξ hξ R hR
  obtain ⟨g,hg,χ,hg0,_,hnorm,hp,hχ,hfac⟩ := ModeLift.numberField_conductor F hf0 hξ
  have hsum : (∑ y ∈ S i with ∀ j, AmbientTile.scaled b H y j ∈ R j,
      (w i y : ℂ) * ModeLift.ofMode ξ (Ideal.Quotient.mk f y)) =
      ∑ y ∈ S i with ∀ j, AmbientTile.scaled b H y j ∈ R j,
      (w i y : ℂ) * χ (Ideal.Quotient.mk g y) := by
    refine sum_congr rfl fun y hy => ?_
    have u := hu y (mem_filter.mp hy).1
    have he := hfac u.unit
    rw [u.unit_spec, Ideal.Quotient.factor_mk] at he
    rw [he]
  rw [hsum]
  by_cases hgd : g ∣ D
  · have hgn : Ideal.absNorm g ≤ Ideal.absNorm D :=
      Nat.le_of_dvd (Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp hD))
        (Ideal.absNorm_dvd_absNorm_of_le (Ideal.dvd_iff_le.mp hgd))
    exact (SmallMode.box G i g hg0 ((Nat.cast_le.mpr hgn).trans hn) χ hχ R hR).trans hsmall
  obtain ⟨j,hj,hmeet⟩ := FreeUnits.hits hf (Ideal.dvd_iff_le.mpr hg) hgd
  refine le_trans (le_of_eq (congrArg (fun a : ℂ => ‖a‖) ?_))
    (h j _ (hz j hj) g hg0 ((Nat.cast_le.mpr hnorm).trans hsize) hmeet χ hp i R hR)
  refine sum_congr ?_ (fun _ _ => rfl)
  ext x
  simp only [mem_filter]

omit [NumberField F] in
/-- A partition need only be rectangular on the finite support. -/
theorem cells [Fintype (𝓞 F ⧸ f)ˣ] (h : Tests b H δ S w i f)
    {K : Type*} (k : ↥(S i) → K)
    (hk : ∀ c, ∃ R : J → Set ℝ, (∀ j, (R j).OrdConnected) ∧
      ∀ x : ↥(S i), k x = c ↔ ∀ j, AmbientTile.scaled b H x.val j ∈ R j)
    (u : ↥(S i) → (𝓞 F ⧸ f)ˣ) (hu : ∀ x, (u x).val = Ideal.Quotient.mk f x.val)
    (c : K) (ξ : Mode (𝓞 F ⧸ f)ˣ) (hξ : ξ ≠ 0) :
    ‖coeff (MixingTransfer.cell (ModeLift.residueLaw (fun x => w i x.val) u) k c) ξ‖ ≤ δ := by
  obtain ⟨R,hR,hr⟩ := hk c
  rw [ModeLift.original _ _ _ hu]
  refine le_trans (le_of_eq (congrArg (fun a : ℂ => ‖a‖) ?_)) (h.2 ξ hξ R hR)
  rw [sum_filter, sum_filter, Finset.sum_subtype (S i) (p := fun y => y ∈ S i) (by simp)]
  refine sum_congr rfl fun y _ => ?_
  simp only [hr y]

end FreeCancellation
#print axioms FreeCancellation.bound
#print axioms FreeCancellation.cells
