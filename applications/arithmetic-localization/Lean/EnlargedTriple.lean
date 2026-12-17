import AssignedPositions
import FrozenEvidence

/-! The sign of the third coefficient is included in d. Every
coefficient is multiplied by the prescribed product from its block. -/

noncomputable section
open Finset Real Function Filter NumberField SingularProduct
open scoped Classical BigOperators
set_option maxHeartbeats 1600000
namespace ArithmeticLocalization.Assignment
open ArithmeticLocalization.Frequency ColorVariance
variable {F : Type} [Field F] [NumberField F]
    {X T b : ℝ} {S : Finset (𝓞 F)} {w : S → ℝ}
open WeightFive.FourierCount
variable {m : ℕ} {g : S → Axis F → ℝ}
open Condition Factors
variable {r n K J : ℕ} {d : MainData.Coeff F} {H B : ℝ}


def enlarge (d : MainData.Coeff F) (z : Fin 3 → 𝓞 F) (hn : ∀ i, z i ≠ 0)
    (hd : ∀ i, IsCoprime (z i) (d.a*d.b*d.c))
    (hp : ∀ i j, i ≠ j → IsCoprime (z i) (z j)) : MainData.Coeff F where
  a := d.a * z 0
  b := d.b * z 1
  c := d.c * z 2
  ne := by
    rw [show d.a*z 0*(d.b*z 1)*(d.c*z 2) = d.a*d.b*d.c*(z 0*z 1*z 2) by ring]
    exact mul_ne_zero d.ne (mul_ne_zero (mul_ne_zero (hn 0) (hn 1)) (hn 2))
  ab := (d.ab.mul_right (hd 1).of_mul_right_left.of_mul_right_left.symm).mul_left
    ((hd 0).of_mul_right_left.of_mul_right_right.mul_right (hp 0 1 (by decide)))
  ac := (d.ac.mul_right (hd 2).of_mul_right_left.of_mul_right_left.symm).mul_left
    ((hd 0).of_mul_right_right.mul_right (hp 0 2 (by decide)))
  bc := (d.bc.mul_right (hd 2).of_mul_right_left.of_mul_right_right.symm).mul_left
    ((hd 1).of_mul_right_right.mul_right (hp 1 2 (by decide)))
  two := by
    intro p h
    rw [show d.a*z 0*(d.b*z 1)*(d.c*z 2) = d.a*d.b*d.c*(z 0*z 1*z 2) by ring]
    exact Ideal.mul_mem_right _ _ (d.two p h)

theorem Candidates.record (h : Candidates X T b S w) (hx : 0 < X)
    {I : Type} [Fintype I] (u : I → 𝓞 F) (hu : ∀ i, u i ∈ S)
    (hc : Fintype.card I ≤ 2*n) {e : MainData.Coeff F}
    (he : e.a*e.b*e.c = d.a*d.b*d.c * ∏ i, u i)
    (hj : (Euler.support F d).card ≤ J) (hs : Euler.support F d ⊆ primesUpTo F X) :
    Nonempty (Frozen d e J n X) := by
  refine ⟨⟨I,univ,fun i => Ideal.span {u i},
    fun i => mt Ideal.span_singleton_eq_bot.mp (h.nonzero _ (hu i)),?_,
    by simpa using hc,fun i _ => h.omega _ (hu i),?_,hj,hs⟩⟩
  · rw [Lifts.principal,Lifts.principal,he,Ideal.prod_span_singleton,
      Ideal.span_singleton_mul_span_singleton]
  · intro i _ p hp
    have hm : u i ∈ p.asIdeal := by
      rw [← Ideal.span_singleton_le_iff_mem,← Ideal.dvd_iff_le]
      exact (mem_divisors _ _).mp hp
    refine ⟨?_,(mem_primesUpTo F hx p).mp (h.smooth _ (hu i) p hm)⟩
    exact lt_of_not_ge (fun hn => h.rough _ (hu i) p
      ((mem_primesUpTo F (show 0 < Euler.rough X from exp_pos _) p).mpr hn) hm)

end ArithmeticLocalization.Assignment
#print axioms ArithmeticLocalization.Assignment.enlarge
#print axioms ArithmeticLocalization.Assignment.Candidates.record
