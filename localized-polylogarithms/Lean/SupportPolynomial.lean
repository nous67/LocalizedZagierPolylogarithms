import Mathlib

/-!
# Differences of a multivariate polynomial

Translating each coordinate by a constant and subtracting the original
polynomial lowers total degree. A constant is killed in one step, so any
list of more differences than the original degree gives the zero polynomial.
The shifts may differ and the variable set need not be finite.
-/
noncomputable section
open MvPolynomial
namespace SupportPolynomial
set_option maxHeartbeats 1600000

variable {σ R : Type*} [CommRing R] (v : σ → R)

def translate : MvPolynomial σ R →ₐ[R] MvPolynomial σ R :=
  bind₁ (fun i => X i + C (v i))

def step (P : MvPolynomial σ R) := translate v P - P

theorem eval_translate (x : σ → R) (P : MvPolynomial σ R) :
    eval x (translate v P) = eval (x + v) P := by
  change aeval x (bind₁ (fun i => X i + C (v i)) P) = aeval (x+v) P
  rw [aeval_bind₁]
  congr 2
  funext i
  rw [map_add,aeval_X,aeval_C]
  rfl

theorem eval_step (x : σ → R) (P : MvPolynomial σ R) :
    eval x (step v P) = eval (x + v) P - eval x P := by
  rw [step,map_sub,eval_translate]

@[simp] theorem step_C (c : R) : step v (C c) = 0 := by
  rw [step,translate,bind₁_C_right,sub_self]

theorem step_of_degree_zero {P : MvPolynomial σ R} (h : P.totalDegree = 0) :
    step v P = 0 := by
  rw [totalDegree_eq_zero_iff_eq_C.mp h,step_C]

theorem step_mul_X (P : MvPolynomial σ R) (i : σ) :
    step v (P * X i) = step v P * (X i + C (v i)) + P * C (v i) := by
  rw [step,map_mul,step,translate,bind₁_X_right]
  ring

variable [IsDomain R]

theorem degree_step_monomial (m : σ →₀ ℕ) (c : R) :
    (step v (monomial m c)).totalDegree ≤ (monomial m c).totalDegree - 1 := by
  refine induction_on_monomial
    (motive := fun P : MvPolynomial σ R => (step v P).totalDegree ≤ P.totalDegree - 1)
    ?_ ?_ m c
  · intro a
    simp
  intro P i hP
  by_cases hp : P = 0
  · simp [hp,step]
  rw [step_mul_X,totalDegree_mul_of_isDomain hp (X_ne_zero i),totalDegree_X,Nat.add_sub_cancel]
  refine (totalDegree_add _ _).trans (max_le ?_ ?_)
  · by_cases hd : P.totalDegree = 0
    · simp [step_of_degree_zero v hd]
    have hv : (X i + C (v i)).totalDegree ≤ 1 := by
      simpa using totalDegree_add (X i) (C (v i))
    exact (totalDegree_mul _ _).trans ((Nat.add_le_add hP hv).trans
      (Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hd)).le)
  · simpa using totalDegree_mul P (C (v i))

theorem degree_step (P : MvPolynomial σ R) :
    (step v P).totalDegree ≤ P.totalDegree - 1 := by
  have he : step v P = ∑ m ∈ P.support, step v (monomial m (coeff m P)) := by
    unfold step
    rw [Finset.sum_sub_distrib,← map_sum,← P.as_sum]
  rw [he]
  apply totalDegree_finsetSum_le
  intro m hm
  refine (degree_step_monomial _ _ _).trans (Nat.sub_le_sub_right ?_ _)
  rw [totalDegree_monomial _ (mem_support_iff.mp hm)]
  exact le_totalDegree hm

omit [IsDomain R] in
def iterated (vs : List (σ → R)) (P : MvPolynomial σ R) : MvPolynomial σ R :=
  vs.foldr step P

theorem degree_iterated (vs : List (σ → R)) (P : MvPolynomial σ R) :
    (iterated vs P).totalDegree ≤ P.totalDegree - vs.length := by
  induction vs with
  | nil => simp [iterated]
  | cons v vs ih =>
    rw [List.length_cons]
    change (step v (iterated vs P)).totalDegree ≤ _
    exact (degree_step v _).trans ((Nat.sub_le_sub_right ih _).trans (by omega))

theorem iterated_zero (vs : List (σ → R)) (P : MvPolynomial σ R)
    (h : P.totalDegree < vs.length) : iterated vs P = 0 := by
  cases vs with
  | nil => simp at h
  | cons v vs =>
    rw [List.length_cons] at h
    change step v (iterated vs P) = 0
    apply step_of_degree_zero
    exact Nat.eq_zero_of_le_zero ((degree_iterated vs P).trans (by omega))

end SupportPolynomial
#print axioms SupportPolynomial.eval_step
#print axioms SupportPolynomial.degree_step
#print axioms SupportPolynomial.degree_iterated
#print axioms SupportPolynomial.iterated_zero
