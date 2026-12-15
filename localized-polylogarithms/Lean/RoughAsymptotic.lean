import RoughCube
import PrimeSieve

/-! # Uniform asymptotic estimates before the coloring

Vary the translate, side length, modulus and unit class after the
threshold has been set. No analytic hypothesis about ideals is needed.
-/
noncomputable section
open NumberField Finset Filter Real
open scoped Classical
namespace RoughCube
open SingularProduct RoughPrime

variable {F : Type*} [Field F] [NumberField F] {J : Type*} [Fintype J]
  (b : Module.Basis J ℤ (𝓞 F))

theorem uniform (B P : ℝ) :
    ∀ᶠ t : ℕ in atTop, ∀ z : 𝓞 F, ∀ M : ℕ, exp (9 * (t:ℝ)^3) ≤ M →
      ∀ q : Ideal (𝓞 F), q ≠ ⊥ → (Ideal.absNorm q : ℝ) ≤ exp (B*t) →
      ∀ v : 𝓞 F ⧸ q, IsUnit v →
      |(((cube b z M (exp ((t:ℝ)^2))).filter (fun x => Ideal.Quotient.mk q x = v)).card : ℝ) /
        (M:ℝ)^Fintype.card J - model F (exp ((t:ℝ)^2)) q| ≤ exp (-P*t) := by
  obtain ⟨K,_,hK⟩ := PrimeSieve.log_bound F
  filter_upwards [hK, SieveTail.tile_error (ι := Pr F) (Fintype.card J) B K P]
    with t hlog herr z M hM q hq hn v hv
  have hm : 0 < M := by exact_mod_cast (exp_pos _).trans_le hM
  have hpos : (1:ℝ) ≤ Ideal.absNorm q := by
    exact_mod_cast Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp hq)
  let W := exp ((t:ℝ)^2)
  let S := eligible F W q
  have hs : S ⊆ primesUpTo F W := Finset.filter_subset _ _
  have hrate (p : Pr F) (_ : p ∈ S) : 0 ≤ rate F p := (rate_bounds F p).1
  have hup : 1 / (Ideal.absNorm q : ℝ) ≤ 2 :=
    (div_le_self zero_le_one hpos).trans (by norm_num)
  refine (finite_bound b z M (exp_pos _) hm q hq v hv t).trans ?_
  refine le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right hup
    (TileSieve.elem_nonneg hrate t))) ?_
  exact herr S (rate F) W (Ideal.absNorm q) M rfl hrate
    (fun p hp => reciprocal F (exp_pos _) p (hs hp)) (hlog S hs)
    (Nat.cast_nonneg _) hn hM

theorem mass (P : ℝ) :
    ∀ᶠ t : ℕ in atTop, ∀ z : 𝓞 F, ∀ M : ℕ, exp (9 * (t:ℝ)^3) ≤ M →
    1 / exp (t:ℝ) - exp (-P*t) ≤
      ((cube b z M (exp ((t:ℝ)^2))).card : ℝ) / (M:ℝ)^Fintype.card J := by
  filter_upwards [PrimeSieve.density_exp F, uniform b 0 P] with t hd hu z M hM
  have h := hu z M hM ⊤ top_ne_bot (by simp) 1 isUnit_one
  rw [class_top,unit_ideal] at h
  have hv := hd _ (Subset.refl (primesUpTo F (exp ((t:ℝ)^2))))
  rw [one_div, ← exp_neg]
  exact le_trans (sub_le_sub_right hv _) (by
    unfold rate at h
    linarith only [(abs_le.mp h).1])

end RoughCube
#print axioms RoughCube.uniform
#print axioms RoughCube.mass
