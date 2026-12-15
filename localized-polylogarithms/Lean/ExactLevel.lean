import UnitShift
import ShiftEnergy

/-!
# Exact additive level and the smallest nonzero ideals

An additive character of a finite residue ring is called exact here
when it is nontrivial on every nonzero ideal of that ring.
-/
noncomputable section
open Finset UnitMixing ResidueEnergy
open scoped Classical
namespace ExactLevel
variable {R : Type*} [CommRing R] [Fintype R]

def Exact (ψ : AddChar R ℂ) : Prop :=
  ∀ I : Ideal R, I ≠ ⊥ → ∃ x ∈ I, ψ x ≠ 1

theorem vanish {ψ : AddChar R ℂ} (hp : Exact ψ) {J : Ideal R} (hj : J ≠ ⊥) :
    ∑ x ∈ (J : Set R).toFinset, ψ x = 0 := by
  rw [Finset.sum_subtype (p := fun x : R => x ∈ J) _
    (fun x => by simp) ψ]
  let χ : AddChar J ℂ := ψ.compAddMonoidHom J.subtype.toAddMonoidHom
  have hn : χ ≠ 1 := by
    obtain ⟨x, hx, h⟩ := hp J hj
    intro e
    exact h (congrArg (fun c : AddChar J ℂ => c ⟨x,hx⟩) e)
  exact AddChar.sum_eq_zero_of_ne_one hn

variable {K : Type*} [Field K] [Fintype K]

/-- Find a minimal ideal with at least as many elements as a given field quotient.
No decomposition of the ring into local factors is needed. -/
theorem large_atom (f : R →+* K) (hf : Function.Surjective f) :
    ∃ J : Ideal R, IsAtom J ∧ Fintype.card K ≤ Fintype.card J := by
  let S : Set (Ideal R) := {I | ∃ x ∈ I, f x ≠ 0}
  have hS : S.Nonempty := ⟨⊤, 1, Submodule.mem_top, by simp⟩
  obtain ⟨I, hI, hmin⟩ := S.toFinite.exists_minimal hS
  obtain ⟨x,hx,hfx⟩ := hI
  have hI0 : I ≠ ⊥ := by
    intro he
    rw [he, Submodule.mem_bot] at hx
    exact hfx (by rw [hx, map_zero])
  obtain ⟨J,hJ,hJI⟩ := (IsAtomic.eq_bot_or_exists_atom_le I).resolve_left hI0
  obtain ⟨b,hb,hb0⟩ := (Submodule.ne_bot_iff J).mp hJ.1
  have hreg (r : R) (hr : f r ≠ 0) : r * b ≠ 0 := by
    let L : R →ₗ[R] R := LinearMap.mulLeft R r
    have hL : Submodule.map L I ∈ S := by
      refine ⟨r*x, Submodule.mem_map.mpr ⟨x,hx,rfl⟩, ?_⟩
      rw [map_mul]
      exact mul_ne_zero hr hfx
    have hsub : Submodule.map L I ≤ I := by
      intro z hz
      obtain ⟨y,hy,rfl⟩ := Submodule.mem_map.mp hz
      exact I.mul_mem_left _ hy
    have hle : I ≤ Submodule.map L I := hmin hL hsub
    let m : I → I := fun u => ⟨r * u.val, I.mul_mem_left _ u.property⟩
    have hsur : Function.Surjective m := by
      intro z
      obtain ⟨y,hy,he⟩ := Submodule.mem_map.mp (hle z.property)
      exact ⟨⟨y,hy⟩, Subtype.ext he⟩
    intro hz
    have hm : m ⟨b,hJI hb⟩ = m 0 := Subtype.ext (hz.trans (mul_zero r).symm)
    exact hb0 (congrArg Subtype.val (Finite.injective_iff_surjective.mpr hsur hm))
  let g : K → J := fun t => ⟨Function.surjInv hf t * b, J.mul_mem_left _ hb⟩
  refine ⟨J,hJ,Fintype.card_le_of_injective g ?_⟩
  intro u v he
  by_contra hne
  have hd : f (Function.surjInv hf u - Function.surjInv hf v) ≠ 0 := by
    rw [map_sub, Function.surjInv_eq hf u, Function.surjInv_eq hf v]
    exact sub_ne_zero.mpr hne
  apply hreg _ hd
  rw [sub_mul, sub_eq_zero]
  exact congrArg Subtype.val he

/-- The unit average at exact additive level, with a bound depending only
on the density of the units and a single field quotient. -/
theorem unit_energy (f : R →+* K) (hf : Function.Surjective f)
    (T : Finset (AddChar R ℂ)) (ht : ∀ ψ ∈ T, Exact ψ) :
    (∑ ψ ∈ T, ‖unitAverage ψ‖ ^ 2) ≤
      ((Fintype.card R : ℝ) / Fintype.card Rˣ) ^ 2 / Fintype.card K := by
  obtain ⟨J,hj,hsize⟩ := large_atom f hf
  have hne : (J : Set R).toFinset.Nonempty := ⟨0, by simp⟩
  have hsum : ∀ ψ ∈ T, ∑ a ∈ (J : Set R).toFinset, ψ a = 0 :=
    fun ψ hm => vanish (ht ψ hm) hj.1
  have hc : ∀ a ∈ (J : Set R).toFinset,
      ((univ.filter fun x : R => ¬ (IsUnit x ↔ IsUnit (x + a))).card : ℝ) ≤
        2 * (Fintype.card R : ℝ) / Fintype.card K := by
    intro a ha
    apply le_trans (UnitShift.change_card_real hj (show a ∈ J from by simpa using ha))
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by exact_mod_cast hsize)
  have h := ShiftEnergy.doubled_unit_average_energy _ _ hne hsum hc
  rw [show (Fintype.card R : ℝ) * (2 * (Fintype.card R : ℝ) / Fintype.card K) /
      (Fintype.card Rˣ : ℝ) ^ 2 =
      2 * (((Fintype.card R : ℝ) / Fintype.card Rˣ) ^ 2 / Fintype.card K)
      by rw [div_pow]; ring] at h
  exact (mul_le_mul_iff_right₀ (by norm_num : (0:ℝ)<2)).mp h

/-- The complete finite convolution estimate at exact additive level. -/
theorem convolution_energy (f : R →+* K) (hf : Function.Surjective f)
    (T : Finset (AddChar R ℂ)) (ht : ∀ ψ ∈ T, Exact ψ)
    (a b : Rˣ → ℂ) {δ : ℝ} (h : ∀ χ : Mode Rˣ, χ ≠ 0 → ‖coeff a χ‖ ≤ δ) :
    (∑ ψ ∈ T, ‖∑ u : Rˣ, conv a b u * ψ (u : R)‖ ^ 2) ≤
      2 * (Fintype.card R : ℝ) * δ ^ 2 * (∑ u, ‖b u‖ ^ 2) +
      2 * ‖(∑ u, a u) * ∑ u, b u‖ ^ 2 *
        (((Fintype.card R : ℝ) / Fintype.card Rˣ) ^ 2 / Fintype.card K) := by
  refine (ResidueEnergy.convolution_energy T a b h).trans ?_
  apply add_le_add_left
  exact mul_le_mul_of_nonneg_left (unit_energy f hf T ht) (by positivity)

end ExactLevel
#print axioms ExactLevel.convolution_energy
