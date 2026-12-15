import Mathlib

/-!
# Two simple poles cannot be a rational derivative

Write a reduced fraction as p/q. If its derivative is t/s with s squarefree,
then q divides s q'. Put v = s q'/q. The equation gives s p' - pv = tq.
Together these polynomial identities and Bézout for p,q give s ∣ v².
Thus s ∣ v and q ∣ q'. In characteristic zero q must be constant.
For s = X(1-X), evaluating the numerator at zero and one gives both residues.

The variable X may be one coordinate over the field of rational functions
in all the other coordinates.
-/

noncomputable section
open Polynomial
namespace SliceResidue
set_option maxHeartbeats 2200000

variable {K : Type*} [Field K]

theorem squarefree_two : Squarefree ((X : K[X]) * (1-X)) := by
  apply Polynomial.Separable.squarefree
  refine ⟨4,1-2*X,?_⟩
  rw [derivative_mul,derivative_sub,derivative_one,derivative_X]
  ring

theorem denominator_derivative {p q s t : K[X]} (hq : q ≠ 0)
    (hpq : IsCoprime p q) (hs : Squarefree s)
    (h : s * (derivative p * q - p * derivative q) = t * q^2) :
    derivative q = 0 := by
  have hd : q ∣ s * derivative q := by
    apply hpq.symm.dvd_of_dvd_mul_left
    refine ⟨s * derivative p - t * q,?_⟩
    linear_combination -h
  obtain ⟨v,hv⟩ := hd
  have hp : s * derivative p - p * v = t * q := by
    apply mul_right_cancel₀ hq
    linear_combination h + p * hv
  obtain ⟨a,b,hab⟩ := hpq
  have hsq : s ∣ v^2 := by
    refine ⟨a * (v * derivative p - t * derivative q) + b * v * derivative q,?_⟩
    linear_combination -(v^2) * hab - a * v * hp - (b * v - a * t) * hv
  obtain ⟨z,hz⟩ := (hs.dvd_pow_iff_dvd (by decide : 2 ≠ 0)).mp hsq
  apply dvd_derivative_iff.mp
  refine ⟨z,?_⟩
  apply mul_left_cancel₀ hs.ne_zero
  rw [hv,hz]
  ring


theorem polynomial_residues [CharZero K] {p q : K[X]} (hq : q ≠ 0)
    (hpq : IsCoprime p q) {A B : K}
    (h : X * (1-X) * (derivative p * q - p * derivative q) =
      (C A * (1-X) + C B * X) * q^2) :
    A = 0 ∧ B = 0 ∧ derivative p = 0 ∧ derivative q = 0 := by
  have hd := denominator_derivative hq hpq squarefree_two h
  have hc := eq_C_of_derivative_eq_zero hd
  have hn : q.coeff 0 ≠ 0 := by
    intro he
    exact hq (hc.trans (by rw [he,map_zero]))
  have hA : A = 0 := by
    have he := congrArg (eval (0:K)) h
    rw [hc] at he
    simpa [hn] using he.symm
  have hB : B = 0 := by
    have he := congrArg (eval (1:K)) h
    rw [hc] at he
    simpa [hn] using he.symm
  refine ⟨hA,hB,?_,hd⟩
  rw [hA,hB,map_zero,zero_mul,zero_mul,add_zero,zero_mul,hd,mul_zero,sub_zero] at h
  exact (mul_eq_zero.mp ((mul_eq_zero.mp h).resolve_left squarefree_two.ne_zero)).resolve_right hq


/-- The ordinary quotient rule, before choosing a presentation. -/
def quotient (p q : K[X]) : RatFunc K :=
  algebraMap K[X] (RatFunc K) (derivative p * q - p * derivative q) /
    algebraMap K[X] (RatFunc K) (q^2)

def diff (r : RatFunc K) : RatFunc K := quotient r.num r.denom

theorem of_derivation (D : Derivation K (RatFunc K) (RatFunc K))
    (hD : D RatFunc.X = 1) (r : RatFunc K) : D r = diff r := by
  have hpoly (p : K[X]) :
      D (algebraMap K[X] (RatFunc K) p) = algebraMap K[X] (RatFunc K) (derivative p) := by
    simpa only [RatFunc.aeval_X_left_eq_algebraMap,hD,smul_eq_mul,mul_one]
      using D.comp_aeval_eq (RatFunc.X : RatFunc K) p
  conv_lhs => rw [← r.num_div_denom]
  rw [Derivation.leibniz_div,hpoly,hpoly,smul_eq_mul,smul_eq_mul,smul_eq_mul,
    diff,quotient,map_sub,map_mul,map_mul,map_pow,div_eq_mul_inv,inv_pow]
  ring

theorem one_sub_X_ne : (1 - RatFunc.X : RatFunc K) ≠ 0 := by
  have hn : (1 - X : K[X]) ≠ 0 :=
    right_ne_zero_of_mul (squarefree_two (K := K)).ne_zero
  simpa only [map_sub,map_one,RatFunc.algebraMap_X] using RatFunc.algebraMap_ne_zero hn

variable [CharZero K]

/-- Residue cancellation at the two points and the constant field conclusion. -/
theorem residues {r : RatFunc K} {A B : K}
    (h : diff r = RatFunc.C A / RatFunc.X + RatFunc.C B / (1 - RatFunc.X)) :
    A = 0 ∧ B = 0 ∧ ∃ c : K, r = RatFunc.C c := by
  have hpoly : X * (1-X) * (derivative r.num * r.denom - r.num * derivative r.denom) =
      (C A * (1-X) + C B * X) * r.denom^2 := by
    apply RatFunc.algebraMap_injective K
    rw [diff,quotient,div_add_div _ _ RatFunc.X_ne_zero one_sub_X_ne,
      div_eq_div_iff (RatFunc.algebraMap_ne_zero (pow_ne_zero _ r.denom_ne_zero))
        (mul_ne_zero RatFunc.X_ne_zero one_sub_X_ne)] at h
    rw [map_mul,map_mul,map_sub,map_one,RatFunc.algebraMap_X,map_mul,map_add,map_mul,
      map_mul,RatFunc.algebraMap_C,RatFunc.algebraMap_C,map_sub _ (1 : K[X]),map_one,RatFunc.algebraMap_X]
    convert h using 1 <;> ring
  obtain ⟨hA,hB,hp,hq⟩ := polynomial_residues r.denom_ne_zero r.isCoprime_num_denom hpoly
  refine ⟨hA,hB,r.num.coeff 0 / r.denom.coeff 0,?_⟩
  conv_lhs => rw [← r.num_div_denom,eq_C_of_derivative_eq_zero hp,eq_C_of_derivative_eq_zero hq]
  rw [RatFunc.algebraMap_C,RatFunc.algebraMap_C,map_div₀]

theorem derivation_residues (D : Derivation K (RatFunc K) (RatFunc K))
    (hD : D RatFunc.X = 1) {r : RatFunc K} {A B : K}
    (h : D r = RatFunc.C A / RatFunc.X + RatFunc.C B / (1 - RatFunc.X)) :
    A = 0 ∧ B = 0 ∧ ∃ c : K, r = RatFunc.C c :=
  residues ((of_derivation D hD r).symm.trans h)

theorem diff_eq_zero {r : RatFunc K} (h : diff r = 0) :
    ∃ c : K, r = RatFunc.C c :=
  (residues (r := r) (A := 0) (B := 0) (by simp [h])).2.2

end SliceResidue

#print axioms SliceResidue.denominator_derivative
#print axioms SliceResidue.polynomial_residues
#print axioms SliceResidue.residues
#print axioms SliceResidue.derivation_residues
#print axioms SliceResidue.diff_eq_zero
