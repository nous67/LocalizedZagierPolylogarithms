import SlicePools

/-!
# Difference directions on a largest support

Every selected difference conserves the three totals. For any competing
support one selected direction leaves the coefficient constant, so the
(D+1)-st derivative kills its product with a polynomial of degree at most D
on the line. No smoothness of that coefficient is needed for this step.
-/
noncomputable section
open Finset DirectLabels
open scoped Classical
namespace SlicePools
set_option maxHeartbeats 1900000

variable {C I V : Type} [Fintype C] [Fintype I] [DecidableEq C] [DecidableEq I]
    {r : ℕ} {G : Groups C r} {e : I ↪ C} {T : Finset I} (p : Plan G e T)
    [AddCommGroup V]

def difference (i l : I) (b : V) (j : I) : V :=
  (if j = i then b else 0) - (if j = l then b else 0)

theorem Plan.total {i l : I} (hi : i ∈ T) (hl : l ∈ p.pool (e i)) (a : C) (b : V) :
    ∑ j ∈ univ.filter (fun j => e j ∈ block G a), difference i l b j = 0 := by
  have eq := (p.partner hi hl).2.2.1
  have he : e l ∈ block G a ↔ e i ∈ block G a := by
    constructor
    · intro h
      rw [← block_same G h,eq]
      exact block_self G _
    · intro h
      rw [← block_same G h,← eq]
      exact block_self G _
  simp only [difference,sum_sub_distrib,sum_ite_eq',mem_filter,mem_univ,true_and,he,sub_self]

omit [Fintype I] in
theorem Plan.reserve_fixed {i l : I} (hi : i ∈ T) (hl : l ∈ p.pool (e i)) (a : C) (b : V) :
    difference i l b (p.reserve a) = 0 := by
  obtain ⟨hm,hn⟩ := p.inside a _ (mem_insert_self _ _)
  have h₁ : p.reserve a ≠ i := fun h => hn (h.symm ▸ hi)
  have h₂ : p.reserve a ≠ l := by
    intro h
    have he := (p.partner hi hl).2.2.1.symm.trans (h ▸ block_same G hm)
    exact p.apart a (by rw [h,← (p.same _ _ he).2]; exact hl)
  simp only [difference,if_neg h₁,if_neg h₂,sub_zero]

theorem iterated_eval (q : Polynomial ℝ) (n : ℕ) :
    iteratedDeriv n (fun t => q.eval t) =
      fun t => (Polynomial.derivative^[n] q).eval t := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [iteratedDeriv_succ,ih,Function.iterate_succ_apply']
    funext t
    exact Polynomial.deriv _

variable [Module ℝ V]

omit [Fintype I] in
theorem Plan.kill (U : Finset I) (hle : U.card ≤ T.card) (hne : U ≠ T) :
    ∃ i ∈ T, ∃ l ∈ p.pool (e i), ∀ (z : I → V) (b : V) (f : (I → V) → ℝ),
      (∀ x y, (∀ j ∈ U, x j = y j) → f x = f y) →
      ∀ (D : ℕ) (q : Polynomial ℝ), q.natDegree ≤ D →
        iteratedDeriv (D+1) (fun t : ℝ =>
          f (z + t • difference i l b) * q.eval t) = 0 := by
  obtain ⟨i,hi,l,hl,hi',hl'⟩ := p.missing U hle hne
  refine ⟨i,hi,l,hl,?_⟩
  intro z b f hf D q hq
  have hc (t : ℝ) : f (z + t • difference i l b) = f z := by
    apply hf
    intro j hj
    have h₁ : j ≠ i := fun h => hi' (h ▸ hj)
    have h₂ : j ≠ l := fun h => hl' (h ▸ hj)
    simp [difference,h₁,h₂]
  let Q := Polynomial.C (f z) * q
  have hd : Q.natDegree < D + 1 :=
    (Polynomial.natDegree_C_mul_le _ _).trans_lt (Nat.lt_succ_of_le hq)
  have he (t : ℝ) : f (z + t • difference i l b) * q.eval t = Q.eval t := by
    simp only [hc,Q,Polynomial.eval_mul,Polynomial.eval_C]
  simp only [he,iterated_eval,Polynomial.iterate_derivative_eq_zero hd,Polynomial.eval_zero]
  rfl

end SlicePools
#print axioms SlicePools.Plan.total
#print axioms SlicePools.Plan.reserve_fixed
#print axioms SlicePools.Plan.kill
