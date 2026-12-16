import LocalizationTransfer

/-! Restriction to the solution set, followed by interpolation in the
exponents. No restrictions are placed on the interpolated points, which
need not be solutions of the original equation. -/
open scoped Classical
open MvPolynomial
noncomputable section
namespace ArithmeticLocalization
variable {ι B σ : Type*} {n m : ℕ}

theorem Low.mono {f : (ι → B) → ℝ} (h : Low n f) (hn : n ≤ m) : Low m f := by
  induction h with
  | localTerm s hs f he => exact .localTerm s (hs.trans hn) _ he
  | add _ _ ih ik => exact .add ih ik

theorem Low.mul {f g : (ι → B) → ℝ} (hf : Low n f) (hg : Low m g) :
    Low (n+m) (fun x => f x * g x) := by
  induction hf with
  | localTerm s hs f he =>
    induction hg with
    | localTerm t ht g hh =>
      refine Low.localTerm (s ∪ t) ((Finset.card_union_le ..).trans (Nat.add_le_add hs ht)) _ ?_
      intro x y hxy
      exact congrArg₂ (· * ·) (he x y fun j hj => hxy j (Finset.mem_union_left _ hj))
        (hh x y fun j hj => hxy j (Finset.mem_union_right _ hj))
    | add _ _ ih ik => simp only [mul_add]; exact .add ih ik
  | add _ _ ih ik => simp only [add_mul]; exact .add ih ik

theorem Low.pow {f : (ι → B) → ℝ} (hf : Low 1 f) (k : ℕ) :
    Low k (fun x => f x ^ k) := by
  induction k with
  | zero => exact .localTerm ∅ (by simp) _ (by simp)
  | succ k ih => simp only [pow_succ]; exact ih.mul hf

theorem Low.prod {T : Type*} (s : Finset T) (d : T → ℕ) (f : T → (ι → B) → ℝ)
    (h : ∀ j, Low (d j) (f j)) :
    Low (∑ j ∈ s, d j) (fun x => ∏ j ∈ s, f j x) := by
  induction s using Finset.induction_on with
  | empty => simp; exact .localTerm ∅ (by simp) _ (by simp)
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi,Finset.prod_insert hi]
    exact (h i).mul ih

/-- Each log coordinate is a constant plus a sum of one-position functions. -/
theorem low_substitution (p : MvPolynomial σ ℝ) (hp : p.totalDegree ≤ n)
    (z : (ι → B) → σ → ℝ) (h : ∀ j, Low 1 (fun x => z x j)) :
    Low n (fun x => eval (z x) p) := by
  conv => arg 2; ext x; rw [p.as_sum,eval_sum]
  apply Low.sum
  intro d hd
  simp only [eval_monomial,Finsupp.prod]
  have c : Low 0 (fun _ : ι → B => coeff d p) := .localTerm ∅ (by simp) _ (by simp)
  refine (c.mul (Low.prod d.support d (fun j x => z x j ^ d j)
    (fun j => (h j).pow _))).mono ?_
  rw [zero_add]
  exact (le_totalDegree hd).trans hp

def line (a b : σ → ℝ) (t : ℝ) : σ → ℝ := fun i => a i + t * b i

theorem interpolate (p : MvPolynomial σ ℝ) (hp : p.totalDegree ≤ n)
    (a b : σ → ℝ) (T : Finset ℝ) (ht : n < T.card)
    (h : ∀ t ∈ T, eval (line a b t) p = 0) (t : ℝ) : eval (line a b t) p = 0 := by
  let v (i : σ) := Polynomial.C (a i) + Polynomial.X * Polynomial.C (b i)
  let φ := eval₂Hom Polynomial.C v
  have hv (i : σ) : (v i).natDegree ≤ 1 := by
    refine (Polynomial.natDegree_add_le _ _).trans (max_le (by simp) ?_)
    exact Polynomial.natDegree_mul_le.trans (by simp)
  have he (r : ℝ) : (Polynomial.evalRingHom r).comp φ = eval (line a b r) := by
    apply MvPolynomial.ringHom_ext
    · intro x; simp [φ]
    · intro i; simp [φ,v,line]; exact mul_comm _ _
  have hd : (φ p).natDegree ≤ n := by
    conv_lhs => rw [p.as_sum,map_sum]
    apply Polynomial.natDegree_sum_le_of_forall_le
    intro d hmem
    unfold φ
    rw [eval₂Hom_monomial]
    refine Polynomial.natDegree_mul_le.trans ?_
    rw [Polynomial.natDegree_C,zero_add,Finsupp.prod]
    refine (Polynomial.natDegree_prod_le _ _).trans (le_trans ?_ ((le_totalDegree hmem).trans hp))
    exact Finset.sum_le_sum (fun i _ => Polynomial.natDegree_pow_le.trans
      ((Nat.mul_le_mul_left _ (hv i)).trans (by simp)))
  have e : φ p = 0 := by
    apply Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero' (φ p) T _ (hd.trans_lt ht)
    intro r hr
    change (Polynomial.evalRingHom r).comp φ p = 0
    rw [he]; exact h r hr
  rw [← he,RingHom.comp_apply,e,map_zero]

/-- Finite interpolation trees allow the nodes chosen at a later stage
to depend on all the earlier choices. -/
inductive Reach (n : ℕ) (S : Set (σ → ℝ)) : (σ → ℝ) → Prop
  | seed (z) (h : z ∈ S) : Reach n S z
  | extrapolate (a b : σ → ℝ) (T : Finset ℝ) (ht : n < T.card)
      (h : ∀ t ∈ T, Reach n S (line a b t)) (r : ℝ) : Reach n S (line a b r)

theorem Reach.zero {S : Set (σ → ℝ)} {z : σ → ℝ} (hz : Reach n S z)
    (p : MvPolynomial σ ℝ) (hp : p.totalDegree ≤ n)
    (h : ∀ w ∈ S, eval w p = 0) : eval z p = 0 := by
  induction hz with
  | seed w hw => exact h w hw
  | extrapolate a b T ht _ r ih => exact interpolate p hp a b T ht ih r

end ArithmeticLocalization
#print axioms ArithmeticLocalization.low_substitution
#print axioms ArithmeticLocalization.interpolate
#print axioms ArithmeticLocalization.Reach.zero
