import TileProgression
import PrimitiveOrthogonality

/-!
# Cancellation on translated integral-basis cubes

For each residue class choose a small representative. Each corresponding
translate of an inner cube lies inside the full cube. Averaging the sums on
these translates gives zero for any function of mean zero on the quotient.
Consequently only one boundary shell is lost, without a factor for the
number of residue classes.
-/
noncomputable section
open NumberField Finset TileProgression
open scoped Classical
namespace ResidueCancellation

/-- A nontrivial twist by a unit forces exact cancellation, also in rings
with zero divisors. -/
theorem twisted {R : Type*} [CommRing R] [Fintype R] (f : R → ℂ) (u : Rˣ) (c : ℂ)
    (hc : c ≠ 1) (htwist : ∀ x, f (↑u * x) = c * f x) : ∑ x, f x = 0 := by
  refine eq_zero_of_mul_eq_self_left hc ?_
  rw [mul_sum]
  exact Fintype.sum_bijective _ (Units.mulLeft_bijective u) _ f
    (fun x => (htwist x).symm)

private theorem centered {κ : Type*} [Fintype κ] [Nonempty κ] (g : κ → ℂ)
    (hg : ∑ i, g i = 0) {z : ℂ} {C : ℝ} (h : ∀ i, ‖z - g i‖ ≤ C) :
    ‖z‖ ≤ C := by
  have he := norm_sum_le_of_le univ (f := fun i => z - g i)
    (n := fun _ => C) (fun i _ => h i)
  rw [sum_sub_distrib, hg, sub_zero, sum_const, sum_const, card_univ, nsmul_eq_mul,
    nsmul_eq_mul, norm_mul, Complex.norm_natCast] at he
  exact le_of_mul_le_mul_left he (by positivity)

variable {F : Type*} [Field F] [NumberField F] {J : Type*} [Fintype J]
    (b : Module.Basis J ℤ (𝓞 F)) (z : 𝓞 F) (M : ℕ)

omit [NumberField F] in
/-- The difference from each shifted inner sum costs at most one shell. -/
theorem compare_shift (f : 𝓞 F → ℂ) (hb : ∀ x, ‖f x‖ ≤ 1)
    (n : ℕ) {y : 𝓞 F} (hy : y ∈ points b 0 n) :
    ‖(∑ x ∈ points b z M, f x) - ∑ x ∈ points b z (M-n), f (x+y)‖ ≤
      (M:ℝ)^Fintype.card J - (↑(M-n) : ℝ)^Fintype.card J := by
  let S := points b z (M-n)
  let T := points b z M
  let R := S.image (fun x => x+y)
  have hsub : R ⊆ T := by
    intro x hx
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hx
    exact shift b z M ha hy
  have hcard : R.card = (M-n)^Fintype.card J := by
    unfold R S
    rw [card_image_of_injective _ (add_left_injective y), card_points]
  have hs : ∑ x ∈ R, f x = ∑ x ∈ S, f (x+y) :=
    sum_image (add_left_injective y).injOn
  rw [← hs, ← sum_sdiff_eq_sub hsub]
  have he := norm_sum_le_of_le (T \ R) (f := f) (n := fun _ => (1:ℝ)) (fun x _ => hb x)
  rw [sum_const, nsmul_eq_mul, mul_one, card_sdiff_of_subset hsub,
    Nat.cast_sub (card_le_card hsub), hcard, card_points, Nat.cast_pow, Nat.cast_pow] at he
  exact he

/-- Sharp mean bound for every bounded centered quotient function.
The estimate is uniform in the translate and also applies for N(I)>M. -/
theorem cube (hM : 0 < M) (I : Ideal (𝓞 F)) (hI : I ≠ ⊥)
    [Fintype (𝓞 F ⧸ I)] (f : (𝓞 F ⧸ I) → ℂ) (hb : ∀ x, ‖f x‖ ≤ 1)
    (hc : ∑ x, f x = 0) :
    ‖∑ x ∈ points b z M, f (Ideal.Quotient.mk I x)‖ / (M:ℝ)^Fintype.card J ≤
      (Fintype.card J : ℝ) * Ideal.absNorm I / M := by
  choose y hy hres using representative b I hI
  let g := fun a : 𝓞 F ⧸ I =>
    ∑ x ∈ points b z (M-Ideal.absNorm I), f (Ideal.Quotient.mk I (x+y a))
  have hg : ∑ a, g a = 0 := by
    unfold g
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun x _ => ?_
    simp only [map_add,hres]
    exact (Equiv.sum_comp (Equiv.addLeft (Ideal.Quotient.mk I x)) f).trans hc
  have he := centered g hg (z := ∑ x ∈ points b z M, f (Ideal.Quotient.mk I x))
    (fun a => compare_shift b z M (fun x => f (Ideal.Quotient.mk I x))
      (fun x => hb _) (Ideal.absNorm I) (hy a))
  refine (div_le_div_of_nonneg_right he (by positivity : 0 ≤ (M:ℝ)^Fintype.card J)).trans ?_
  rw [sub_div, div_self (by positivity : (M:ℝ)^Fintype.card J ≠ 0), ← div_pow]
  exact TileProgression.shell M hM _ _



end ResidueCancellation

namespace ResidueCancellation
variable {F : Type*} [Field F] [NumberField F] {ι : Type*} [Fintype ι]
    (b : Module.Basis ι ℤ (𝓞 F)) (z : 𝓞 F) (M : ℕ)

/-- Cancellation for a twisted quotient function modulo the least common
multiple of two ideals. No assumption of coprimality is made. -/
theorem lcm_bound (hM : 0 < M) {I J : Ideal (𝓞 F)} (hI : I ≠ ⊥) (hJ : J ≠ ⊥)
    {X : ℝ} (hi : (Ideal.absNorm I : ℝ) ≤ X) (hj : (Ideal.absNorm J : ℝ) ≤ X)
    (f : (𝓞 F ⧸ (I ⊓ J)) → ℂ) (hb : ∀ x, ‖f x‖ ≤ 1)
    (hu : ∃ (u : (𝓞 F ⧸ (I ⊓ J))ˣ) (c : ℂ), c ≠ 1 ∧ ∀ x, f (↑u * x) = c * f x) :
    ‖∑ x ∈ points b z M, f (Ideal.Quotient.mk (I ⊓ J) x)‖ / (M:ℝ)^Fintype.card ι ≤
      (Fintype.card ι:ℝ) * X^2 / M := by
  have hn : I * J ≠ ⊥ := mul_ne_zero hI hJ
  have hk : I ⊓ J ≠ ⊥ := fun h => hn (le_bot_iff.mp (h ▸ Ideal.mul_le_inf))
  have hp : 0 < Ideal.absNorm (I*J) := Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp hn)
  have hl := Nat.le_of_dvd hp (Ideal.absNorm_dvd_absNorm_of_le Ideal.mul_le_inf)
  rw [map_mul] at hl
  letI : Finite (𝓞 F ⧸ (I ⊓ J)) := (Ideal.absNorm_ne_zero_iff _).mp
    (mt Ideal.absNorm_eq_zero_iff.mp hk)
  letI := Fintype.ofFinite (𝓞 F ⧸ (I ⊓ J))
  obtain ⟨u,c,hc,ht⟩ := hu
  refine (cube b z M hM _ hk f hb (twisted f u c hc ht)).trans ?_
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg M)
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  rw [sq]
  have hx : 0 ≤ X := (Nat.cast_nonneg _).trans hi
  exact le_trans (by exact_mod_cast hl : (Ideal.absNorm (I ⊓ J) : ℝ) ≤
    (Ideal.absNorm I : ℝ) * Ideal.absNorm J)
    (mul_le_mul hi hj (Nat.cast_nonneg _) hx)

open PrimitiveOrthogonality
open scoped ComplexConjugate

/-- Cross correlation of two distinct primitive conductors. The norm of
the common modulus is at most X² even when the two conductors intersect. -/
theorem pair_bound (hM : 0 < M) {I J : Ideal (𝓞 F)} (hI : I ≠ ⊥) (hJ : J ≠ ⊥)
    (hij : I ≠ J) {X : ℝ} (hi : (Ideal.absNorm I : ℝ) ≤ X) (hj : (Ideal.absNorm J : ℝ) ≤ X)
    (χ : MulChar (𝓞 F ⧸ I) ℂ) (ψ : MulChar (𝓞 F ⧸ J) ℂ)
    (hχ : Primitive χ) (hψ : Primitive ψ) :
    ‖∑ x ∈ points b z M, ψ (Ideal.Quotient.mk J x) * star (χ (Ideal.Quotient.mk I x))‖ /
      (M:ℝ)^Fintype.card ι ≤ (Fintype.card ι:ℝ) * X^2 / M := by
  letI : Finite (𝓞 F ⧸ I) := (Ideal.absNorm_ne_zero_iff _).mp
    (mt Ideal.absNorm_eq_zero_iff.mp hI)
  letI : Finite (𝓞 F ⧸ J) := (Ideal.absNorm_ne_zero_iff _).mp
    (mt Ideal.absNorm_eq_zero_iff.mp hJ)
  have hc := lcm_bound b z M hM hJ hI hj hi (pair ψ χ)
    (pair_norm_le ψ χ) (twist ψ χ hψ hχ (Ne.symm hij))
  simp only [pair_mk] at hc
  exact hc

/-- The subtype form is directly usable in the finite amplified sieve. -/
theorem offdiag (hM : 0 < M) {I J : Ideal (𝓞 F)} (hI : I ≠ ⊥) (hJ : J ≠ ⊥)
    (hij : I ≠ J) {X : ℝ} (hi : (Ideal.absNorm I : ℝ) ≤ X) (hj : (Ideal.absNorm J : ℝ) ≤ X)
    (χ : MulChar (𝓞 F ⧸ I) ℂ) (ψ : MulChar (𝓞 F ⧸ J) ℂ)
    (hχ : Primitive χ) (hψ : Primitive ψ) :
    ‖∑ x : ↥(points b z M), ψ (Ideal.Quotient.mk J x.val) *
       conj (χ (Ideal.Quotient.mk I x.val))‖ / (Fintype.card ↥(points b z M) : ℝ) ≤
      (Fintype.card ι:ℝ) * X^2 / M := by
  rw [Finset.sum_coe_sort (points b z M)
    (fun x => ψ (Ideal.Quotient.mk J x) * conj (χ (Ideal.Quotient.mk I x))),
    Fintype.card_coe,card_points,Nat.cast_pow]
  exact pair_bound b z M hM hI hJ hij hi hj χ ψ hχ hψ

end ResidueCancellation
#print axioms ResidueCancellation.twisted
#print axioms ResidueCancellation.compare_shift
#print axioms ResidueCancellation.cube
#print axioms ResidueCancellation.lcm_bound
#print axioms ResidueCancellation.pair_bound
#print axioms ResidueCancellation.offdiag
