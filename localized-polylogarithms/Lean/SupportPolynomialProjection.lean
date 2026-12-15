import SupportTensorPiece
import SupportPolynomialChart

/-!
# Removing a label from the continuous coefficients

Each scalar projection evaluates a coefficient at a fixed node, and
substitutes that same node in the polynomial factor before multiplying
by a Lagrange basis polynomial. Iterating this through every coordinate
of a label removes that label from the support of the coefficient.
-/

noncomputable section
open Finset Metric MvPolynomial
namespace SupportTensor
set_option maxHeartbeats 1600000

variable {I J : Type} [DecidableEq I] [DecidableEq J] {M : ℕ}
    (v : Fin (M+1) → ℝ) (i : I) (j : J)

private def node (t : ℝ) (u : I × J) : MvPolynomial (I × J) ℝ :=
  if u.1 = i ∧ u.2 = j then C t else X u

private def project (t : ℝ) (P : MvPolynomial (I × J) ℝ) (q : Polynomial ℝ) :=
  bind₁ (node i j t) P * Polynomial.aeval (X (i,j)) q

private theorem eval_project (t : ℝ) (P : MvPolynomial (I × J) ℝ) (q : Polynomial ℝ)
    (x : Space I J) :
    eval (Function.uncurry x) (project i j t P q) =
      eval (Function.uncurry (replace i j x t)) P * q.eval (x i j) := by
  have he : eval (Function.uncurry x) ∘ node i j t = Function.uncurry (replace i j x t) := by
    funext ⟨k,b⟩
    by_cases hk : k = i
    · subst k
      by_cases hb : b = j <;> simp [node,Function.uncurry,replace,hb]
    · simp [node,Function.uncurry,replace,hk]
  rw [project,map_mul,SupportPolynomial.eval_bind,he]
  congr 1
  change aeval (Function.uncurry x) (Polynomial.aeval (X (i,j)) q) = _
  rw [← Polynomial.aeval_algHom_apply,aeval_X]
  rfl

variable [Fintype I] [Fintype J] {T : Finset I} {r : ℝ} {f : Space I J → ℝ}

private theorem project_list (hr : 0 < r) (hv : ∀ a, v a ∈ Set.Ioo (-r) r)
    (U : Finset I) (l : List J) (g : Space I J → ℝ) (hg : ContinuousOn g (ball 0 r))
    (hd : ∀ x y, (∀ k ∈ U, x k = y k) → (∀ b ∈ l, x i b = y i b) → g x = g y)
    (P : MvPolynomial (I × J) ℝ) :
    Piece U r (((l.map (scalar v i)).prod) (fun x => g x * eval (Function.uncurry x) P)) := by
  induction l using List.reverseRecOn generalizing g P with
  | nil => exact Piece.basic g hg (fun x y h => hd x y h (by simp)) P
  | append_singleton l j ih =>
    rw [List.map_append,List.prod_append,List.map_singleton,List.prod_singleton,Module.End.mul_apply]
    have he : scalar v i j (fun x => g x * eval (Function.uncurry x) P) =
        ∑ a, fun x => g (replace i j x (v a)) *
          eval (Function.uncurry x) (project i j (v a) P (Lagrange.basis univ v a)) := by
      funext x
      rw [scalar_eval,Finset.sum_apply]
      exact sum_congr rfl fun a _ => by simp only [eval_project,mul_assoc]
    rw [he,map_sum]
    apply Piece.sum
    intro a _
    apply ih (fun x => g (replace i j x (v a)))
    · exact hg.comp ((replace_cont i j).comp
        (continuous_id.prodMk continuous_const)).continuousOn
        (fun _ hx => replace_mem i j hr hx (hv a))
    intro x y hU hc
    apply hd
    · intro k hk
      by_cases h : k = i
      · subst k; simp [replace,hU i hk]
      · simp [replace,h,hU k hk]
    intro b hb
    by_cases h : b = j
    · subst b; simp [replace]
    have hb' : b ∈ l := by simpa [h] using hb
    simp [replace,h,hc b hb']

theorem Piece.scalar (hf : Piece T r f) (v : Fin (M+1) → ℝ) (i : I) (j : J)
    (hr : 0 < r) (hv : ∀ a, v a ∈ Set.Ioo (-r) r) :
    Piece T r (SupportTensor.scalar v i j f) := by
  induction hf with
  | basic g hg hd P =>
    simpa using project_list v i hr hv T [j] g hg (fun x y he _ => hd x y he) P
  | add _ _ a b => rw [map_add]; exact a.add b

theorem Piece.tensor (hf : Piece T r f) (v : Fin (M+1) → ℝ) (i : I)
    (hr : 0 < r) (hv : ∀ a, v a ∈ Set.Ioo (-r) r) :
    Piece (T.erase i) r (SupportTensor.tensor v i f) := by
  induction hf with
  | basic g hg hd P =>
    refine project_list v i hr hv (T.erase i) (univ : Finset J).toList g hg ?_ P
    intro x y hU hc
    apply hd
    intro k hk
    by_cases h : k = i
    · subst k; exact funext fun b => hc b (by simp)
    exact hU k (mem_erase.mpr ⟨h,hk⟩)
  | add _ _ a b => rw [map_add]; exact a.add b

end SupportTensor
#print axioms SupportTensor.Piece.scalar
#print axioms SupportTensor.Piece.tensor
