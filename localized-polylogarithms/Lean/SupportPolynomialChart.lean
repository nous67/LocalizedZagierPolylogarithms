import SupportPolynomial

/-!
# Substitution of a real affine chart into a polynomial

The labels may live in any real vector space E. A family of linear
coordinates φ reads the inputs of a multivariate polynomial. Arbitrary
fixed offsets and linear dependence on the finite set of totals are
implemented by polynomial substitution and preserve the degree bound.
-/

noncomputable section
open MvPolynomial
namespace SupportPolynomial
set_option maxHeartbeats 1700000

variable {σ τ : Type*} (f : σ → MvPolynomial τ ℝ)

theorem eval_bind (x : τ → ℝ) (P : MvPolynomial σ ℝ) :
    eval x (bind₁ f P) = eval (eval x ∘ f) P :=
  (eval_assoc f x P).symm

theorem degree_bind_monomial (hf : ∀ i, (f i).totalDegree ≤ 1)
    (m : σ →₀ ℕ) (c : ℝ) :
    (bind₁ f (monomial m c)).totalDegree ≤ (monomial m c).totalDegree := by
  refine induction_on_monomial
    (motive := fun P : MvPolynomial σ ℝ => (bind₁ f P).totalDegree ≤ P.totalDegree)
    ?_ ?_ m c
  · intro a
    rw [bind₁_C_right,totalDegree_C,totalDegree_C]
  intro P i hP
  by_cases hp : P = 0
  · simp [hp]
  rw [map_mul,bind₁_X_right,totalDegree_mul_of_isDomain hp (X_ne_zero i),totalDegree_X]
  exact (totalDegree_mul _ _).trans (Nat.add_le_add hP (hf i))

theorem degree_bind (hf : ∀ i, (f i).totalDegree ≤ 1) (P : MvPolynomial σ ℝ) :
    (bind₁ f P).totalDegree ≤ P.totalDegree := by
  conv_lhs => rw [P.as_sum,map_sum]
  apply totalDegree_finsetSum_le
  intro m hm
  apply (degree_bind_monomial f hf m _).trans
  rw [totalDegree_monomial _ (mem_support_iff.mp hm)]
  exact le_totalDegree hm

variable {J E I : Type*} [AddCommGroup E] [Module ℝ E] [Fintype J]
    (φ : E →ₗ[ℝ] (σ → ℝ)) (P : MvPolynomial σ ℝ) (c v : E)
    (L : (J → ℝ) →ₗ[ℝ] E) (s : ℝ)

/-- Coordinate polynomials of h ↦ c + L h, after applying φ. -/
def form (i : σ) : MvPolynomial J ℝ :=
  C (φ c i) + ∑ j : J, X j * C (φ (L (Pi.basisFun ℝ J j)) i)

theorem eval_form (h : J → ℝ) : eval h ∘ form φ c L = φ (c + L h) := by
  have hb : ∑ j : J, h j • Pi.basisFun ℝ J j = h := by
    simpa only [Pi.basisFun_repr] using (Pi.basisFun ℝ J).sum_repr h
  funext i
  have he := congrArg (fun x => φ (L x) i) hb
  simp only [map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul] at he
  simp only [Function.comp_apply,form,map_add,map_sum,map_mul,eval_C,eval_X,Pi.add_apply,he]

theorem degree_form (i : σ) : (form φ c L i).totalDegree ≤ 1 := by
  refine (totalDegree_add _ _).trans (max_le (by simp) ?_)
  apply totalDegree_finsetSum_le
  intro j _
  exact (totalDegree_mul _ _).trans (by simp)

def chart : MvPolynomial J ℝ :=
  bind₁ (form φ (c + s • v) L) P

theorem eval_chart (h : J → ℝ) :
    eval h (chart φ P c v L s) = eval (φ (c + s • v + L h)) P := by
  rw [chart,eval_bind,eval_form]

theorem degree_chart : (chart φ P c v L s).totalDegree ≤ P.totalDegree :=
  degree_bind _ (degree_form φ (c + s • v) L) P

section Sum

variable [Fintype I] (u : I → ℝ) (p : I → MvPolynomial σ ℝ)

def sum_chart : MvPolynomial J ℝ :=
  ∑ i, C (u i) * chart φ (p i) c v L s

theorem eval_sum_chart (h : J → ℝ) :
    eval h (sum_chart φ c v L s u p) =
      ∑ i, u i * eval (φ (c + s • v + L h)) (p i) := by
  simp only [sum_chart,map_sum,map_mul,eval_C,eval_chart]

theorem degree_sum_chart {D : ℕ} (hp : ∀ i, (p i).totalDegree ≤ D) :
    (sum_chart φ c v L s u p).totalDegree ≤ D := by
  apply totalDegree_finsetSum_le
  intro i _
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C,zero_add]
  exact (degree_chart _ _ _ _ _ _).trans (hp i)

end Sum
end SupportPolynomial
#print axioms SupportPolynomial.degree_bind
#print axioms SupportPolynomial.eval_chart
#print axioms SupportPolynomial.degree_chart
#print axioms SupportPolynomial.eval_sum_chart
#print axioms SupportPolynomial.degree_sum_chart
