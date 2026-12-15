import Mathlib
/-!
# Explicit interpolation of a column from a finite restriction estimate
X consists of the positive-weight solution points, L is the finite space of
coefficient functions after quotienting redundancies. The columns live in an
arbitrary real vector space. The theorem uses an actual inverse Gram operator.
-/
noncomputable section
open Finset Module
namespace GramWitness

variable {X L V : Type*} [Fintype X] [AddCommGroup L] [Module ℝ L]
  [AddCommGroup V] [Module ℝ V] (w : X → ℝ) (F : X → Dual ℝ L)

def gram : L →ₗ[ℝ] Dual ℝ L where
  toFun u := ∑ x, (w x * F x u) • F x
  map_add' u v := by simp only [map_add, mul_add, add_smul, sum_add_distrib]
  map_smul' c u := by
    simp only [map_smul, RingHom.id_apply, smul_eq_mul, Finset.smul_sum]
    apply sum_congr rfl
    intro x _
    rw [mul_left_comm, mul_smul]

theorem gram_apply (u v : L) :
    gram w F u v = ∑ x, w x * F x u * F x v := by
  simp [gram, LinearMap.sum_apply]

def energy (u : L) := ∑ x, w x * (F x u) ^ 2

theorem diagonal (u : L) : gram w F u u = energy w F u := by
  simp only [gram_apply, energy, pow_two, mul_assoc]

variable [FiniteDimensional ℝ L]
theorem onto (pos : ∀ u, u ≠ 0 → 0 < energy w F u) :
    Function.Surjective (gram w F) := by
  apply (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (Subspace.dual_finrank_eq.symm)).mp
  rw [← LinearMap.ker_eq_bot]
  apply LinearMap.ker_eq_bot'.mpr
  intro u hu
  by_contra h
  have hp := pos u h
  rw [← diagonal, hu] at hp
  exact (lt_irrefl (0:ℝ)) hp

theorem coefficients (pos : ∀ u, u ≠ 0 → 0 < energy w F u)
    (hw : ∀ x, 0 < w x) (m : Dual ℝ L) (C : ℝ) (hp : 0 ≤ C)
    (hm : ∀ u, (m u)^2 ≤ C * energy w F u) :
    ∃ c : X → ℝ, (∀ v, ∑ x, c x * F x v = m v) ∧ ∑ x, c x ^ 2 / w x ≤ C := by
  obtain ⟨u, hu⟩ := onto w F pos m
  refine ⟨fun x => w x * F x u, fun v => ?_, ?_⟩
  · rw [← gram_apply, hu]
  · have he : m u = energy w F u := by rw [← hu, diagonal]
    refine le_trans (b := energy w F u) ?_ ?_
    · refine le_of_eq (sum_congr rfl fun x _ => ?_)
      have h := (hw x).ne'
      field_simp
    · by_cases h : u = 0
      · subst u
        simpa [energy] using hp
      · have h' := hm u
        rw [he, pow_two] at h'
        exact (mul_le_mul_iff_left₀ (pos u h)).mp h'

theorem witness (pos : ∀ u, u ≠ 0 → 0 < energy w F u)
    (hw : ∀ x, 0 < w x) (m : Dual ℝ L) (C : ℝ) (hp : 0 ≤ C)
    (hm : ∀ u, (m u)^2 ≤ C * energy w F u) (col : X → V) (y : V)
    (test : ∀ φ : Dual ℝ V, ∃ v, (∀ x, F x v = φ (col x)) ∧ m v = φ y) :
    ∃ c : X → ℝ, (∑ x, c x • col x) = y ∧ ∑ x, c x ^ 2 / w x ≤ C := by
  obtain ⟨c,hc,hb⟩ := coefficients w F pos hw m C hp hm
  refine ⟨c, sub_eq_zero.mp ?_, hb⟩
  refine (Module.forall_dual_apply_eq_zero_iff (K := ℝ) _).mp ?_
  intro φ
  obtain ⟨v,hv,he⟩ := test φ
  rw [map_sub, map_sum, ← he, ← hc v]
  simp only [map_smul, smul_eq_mul, hv, sub_self]

end GramWitness
#print axioms GramWitness.witness
