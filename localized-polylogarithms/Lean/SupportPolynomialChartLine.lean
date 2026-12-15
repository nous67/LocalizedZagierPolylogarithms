import SupportPolynomialChart

/-!
# Extending polynomial vanishing along the free chart parameter

Fix any desired totals h. The affine line through c + L h with direction
v gives a polynomial in s. Vanishing near zero implies vanishing for every
s, even when the point at s = 1 is outside the original neighborhood.
-/
noncomputable section
open MvPolynomial Filter
open scoped Topology
namespace SupportPolynomial
set_option maxHeartbeats 1500000

theorem unit_zero (Q : MvPolynomial Unit ℝ)
    (hz : ∀ᶠ s : ℝ in 𝓝 0, eval (fun _ => s) Q = 0) : Q = 0 := by
  obtain ⟨r,hr,hsub⟩ := Metric.mem_nhds_iff.mp hz
  have hi : (Metric.ball (0:ℝ) r).Infinite := by
    rw [Real.ball_eq_Ioo]
    exact Set.Ioo_infinite (by linarith)
  apply MvPolynomial.funext_set (fun _ => Metric.ball (0:ℝ) r) (fun _ => hi)
  intro x hx
  have he : x = fun _ => x () := funext (fun i => congrArg x (Subsingleton.elim i ()))
  rw [he,map_zero]
  exact hsub (hx () (Set.mem_univ _))

variable {σ E H I : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup H] [Module ℝ H]
    (φ : E →ₗ[ℝ] (σ → ℝ)) (P : MvPolynomial σ ℝ) (c v : E)
    (L : H →ₗ[ℝ] E) (h : H)

def line : MvPolynomial Unit ℝ :=
  bind₁ (fun i => C (φ c i) + X () * C (φ v i) + C (φ (L h) i)) P

theorem eval_line (s : ℝ) :
    eval (fun _ => s) (line φ P c v L h) = eval (φ (c + s • v + L h)) P := by
  rw [line,eval_bind]
  congr 2
  funext i
  simp only [Function.comp_apply,map_add,map_mul,eval_C,eval_X,map_smul,Pi.add_apply,
    Pi.smul_apply,smul_eq_mul]

theorem degree_line : (line φ P c v L h).totalDegree ≤ P.totalDegree := by
  refine degree_bind _ (fun i => ?_) _
  refine (totalDegree_add _ _).trans (max_le ?_ (by simp))
  refine (totalDegree_add _ _).trans (max_le (by simp) ?_)
  exact (totalDegree_mul _ _).trans (by simp)

theorem line_all (hz : ∀ᶠ s : ℝ in 𝓝 0, eval (φ (c + s • v + L h)) P = 0) (s : ℝ) :
    eval (φ (c + s • v + L h)) P = 0 := by
  have he : line φ P c v L h = 0 := by
    apply unit_zero
    simpa only [eval_line] using hz
  rw [← eval_line,he,map_zero]

theorem line_zero (hz : ∀ᶠ s : ℝ in 𝓝 0, eval (φ (c + s • v + L h)) P = 0) :
    eval (φ (c + (1:ℝ) • v + L h)) P = 0 :=
  line_all φ P c v L h hz 1

variable [Fintype I] (u : I → ℝ) (p : I → MvPolynomial σ ℝ)

theorem sum_line_all (hz : ∀ᶠ s : ℝ in 𝓝 0, (∑ i, u i * eval (φ (c + s • v + L h)) (p i)) = 0)
    (s : ℝ) : (∑ i, u i * eval (φ (c + s • v + L h)) (p i)) = 0 := by
  let Q := ∑ i, C (u i) * p i
  have he (s : ℝ) : eval (φ (c + s • v + L h)) Q =
      ∑ i, u i * eval (φ (c + s • v + L h)) (p i) := by
    simp only [Q,map_sum,map_mul,eval_C]
  rw [← he]
  apply line_all φ Q c v L h _ s
  simpa only [he] using hz

theorem sum_line_zero (hz : ∀ᶠ s : ℝ in 𝓝 0, (∑ i, u i * eval (φ (c + s • v + L h)) (p i)) = 0) :
    (∑ i, u i * eval (φ (c + (1:ℝ) • v + L h)) (p i)) = 0 :=
  sum_line_all φ c v L h u p hz 1

end SupportPolynomial
#print axioms SupportPolynomial.eval_line
#print axioms SupportPolynomial.degree_line
#print axioms SupportPolynomial.line_all
#print axioms SupportPolynomial.line_zero
#print axioms SupportPolynomial.sum_line_zero
