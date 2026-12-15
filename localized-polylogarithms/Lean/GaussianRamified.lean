import GaussianField

/-! # The prime above two in the fourth cyclotomic field -/
noncomputable section
open NumberField
namespace ZagierGaussian
variable (K : Type) [Field K] [NumberField K] [IsCyclotomicExtension {4} ℚ K]

theorem ramified : ∃ P : Ideal (𝓞 K), Ideal.absNorm P = 2 ∧
    Ideal.span {((2 : ℕ) : 𝓞 K)} = P^2 := by
  let i : 𝓞 K := (IsCyclotomicExtension.zeta_spec 4 ℚ K).toInteger
  have hi : IsPrimitiveRoot i 4 :=
    (IsCyclotomicExtension.zeta_spec 4 ℚ K).toInteger_isPrimitiveRoot
  have hi2 : i^2 = -1 :=
    (hi.pow (by decide) (show 4 = 2 * 2 by decide)).eq_neg_one_of_two_right
  let P := Ideal.span ({i-1} : Set (𝓞 K))
  have hp : Ideal.span {((2 : ℕ) : 𝓞 K)} = P^2 := by
    have he : (i-1)^2 = 2 * (-i) := by rw [sub_sq,hi2]; ring
    unfold P; rw [Ideal.span_singleton_pow,he,
      Ideal.span_singleton_mul_right_unit (hi.isUnit (by decide)).neg]
    norm_num
  refine ⟨P,?_,hp⟩
  have hn := norm_nat K 2
  rw [hp,map_pow] at hn
  exact Nat.pow_left_injective (by decide : (2 : ℕ) ≠ 0) hn

end ZagierGaussian
#print axioms ZagierGaussian.ramified
