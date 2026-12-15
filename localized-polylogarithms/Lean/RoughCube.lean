import RoughPrime
import TileSieve
import TileProgression
import SieveTail

/-!
# Rough elements in every unit class on an integral basis cube

The error is explicit for every side length M and truncation depth t.
No equidistribution or character estimate is assumed.
-/
noncomputable section
open NumberField Finset Filter
open scoped Classical
namespace RoughCube
open SingularProduct LocalEuler RoughPrime TileProgression

variable {F : Type*} [Field F] [NumberField F] {J : Type*} [Fintype J]
  (b : Module.Basis J ℤ (𝓞 F)) (z : 𝓞 F) (M : ℕ)

def cube (W : ℝ) := sifted F W (points b z M)

theorem local_bound {W : ℝ} (hw : 0 < W) (hM : 0 < M)
    (q : Ideal (𝓞 F)) (hq : q ≠ ⊥) (v : 𝓞 F ⧸ q)
    (D : Finset (Pr F)) (hD : D ⊆ eligible F W q) :
    |((((points b z M).filter fun x => Ideal.Quotient.mk q x = v).filter
        fun x => ∀ p ∈ D, x ∈ p.asIdeal).card : ℝ) / (M:ℝ)^Fintype.card J -
        1 / (Ideal.absNorm q : ℝ) * ∏ p ∈ D, rate F p| ≤
        (Fintype.card J : ℝ) * Ideal.absNorm q / M * W^D.card := by
  have h := TileProgression.intersection b z M hM q (modulus F D) hq
    (modulus_ne_bot F D) (coprime F hD) v
  rw [rate_product] at h
  simp only [Finset.filter_filter, ← mem_modulus]
  refine h.trans ?_
  rw [← mul_div_right_comm, mul_assoc]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (norm_le F hw hD) (by positivity)) (by positivity)) (by positivity)

/-- The precise one-tail bound after removing the primes in the modulus. -/
theorem finite_bound {W : ℝ} (hw : 0 < W) (hM : 0 < M)
    (q : Ideal (𝓞 F)) (hq : q ≠ ⊥) (v : 𝓞 F ⧸ q) (hv : IsUnit v) (t : ℕ) :
    |(((cube b z M W).filter (fun x => Ideal.Quotient.mk q x = v)).card : ℝ) /
      (M:ℝ)^Fintype.card J - model F W q| ≤
      (Fintype.card J : ℝ) * Ideal.absNorm q / M *
        (1 + ((eligible F W q).card:ℝ) * W)^t +
      1 / (Ideal.absNorm q : ℝ) * TileSieve.elem (eligible F W q) t (rate F) := by
  unfold cube model
  rw [sieve_eq F W _ q v hv]
  apply TileSieve.sift_card _ _ t (fun p x => x ∈ p.asIdeal) _ (by positivity)
    (by positivity) (by positivity) hw.le (fun p _ => rate_bounds F p)
  intro D hD _
  exact local_bound b z M hw hM q hq v D hD

theorem unit_ideal (W : ℝ) :
    model F W ⊤ = ∏ p ∈ primesUpTo F W, (1 - rate F p) := by
  have h : eligible F W ⊤ = primesUpTo F W := by
    exact Finset.filter_true_of_mem fun p _ h => p.isPrime.ne_top (top_le_iff.mp h)
  simp [model,h]

theorem class_top (W : ℝ) :
    (cube b z M W).filter (fun x => Ideal.Quotient.mk ⊤ x = (1 : 𝓞 F ⧸ (⊤ : Ideal (𝓞 F)))) =
      cube b z M W := by
  apply Finset.filter_true_of_mem
  intro x _
  rw [← map_one (Ideal.Quotient.mk (⊤ : Ideal (𝓞 F))), Ideal.Quotient.mk_eq_mk_iff_sub_mem]
  exact Submodule.mem_top

end RoughCube
#print axioms RoughCube.local_bound
#print axioms RoughCube.finite_bound
#print axioms RoughCube.unit_ideal
