import SliceTop

/-!
# The residue operators on weighted components

Every coefficient of weight q in either residue operator is an integral
linear combination of input coefficients of weight q+1. This statement
is natural under arbitrary additive maps on the coefficient field.
It supplies triangularity, extraction of the top, and preservation of
constants of a coefficient derivation in one step.
-/
noncomputable section
open MvPolynomial Finset
namespace SliceTop
set_option maxHeartbeats 1600000

variable {J K : Type*} {N : ℕ} [Field K]

theorem coeff_partial {σ : Type*} (s : σ) (m : σ →₀ ℕ) (P : MvPolynomial σ K) :
    coeff m (pderiv s P) = (m s + 1) • coeff (m + Finsupp.single s 1) P := by
  classical
  induction P using MvPolynomial.induction_on' with
  | add P Q hp hq => rw [map_add,coeff_add,coeff_add,hp,hq,smul_add]
  | monomial u c =>
    rw [pderiv_monomial,coeff_monomial,coeff_monomial]
    by_cases hu : u = m + Finsupp.single s 1
    · subst u
      simp [nsmul_eq_mul,mul_comm]
    · rw [if_neg hu,smul_zero]
      split
      · rename_i he
        by_cases hz : u s = 0
        · rw [hz,Nat.cast_zero,mul_zero]
        · exact False.elim (hu ((Finsupp.sub_add_single_one_cancel hz).symm.trans (by rw [he])))
      · rfl

abbrev Mon (J : Type*) (N : ℕ) := Slot J N →₀ ℕ
abbrev weight : Mon J N → ℕ := Finsupp.weight wt
abbrev deg (P : Poly J K N) := SliceRelation.degree weight P

theorem wt_inc (m : Mon J N) (u : Slot J N) :
    weight (m + Finsupp.single u 1) = weight m + wt u := by
  rw [weight,map_add,Finsupp.weight_single,one_smul]

theorem coeff_step (j : J) (P Q : Poly J K N) (m : Mon J N) (f : K →+ K)
    (h : ∀ v : Mon J N, weight v = weight m + 1 → f (coeff v P) = coeff v Q) :
    f (coeff m (A j P)) = coeff m (A j Q) ∧ f (coeff m (B j P)) = coeff m (B j Q) := by
  classical
  have h₁ (u : Slot J N) (hu : wt u = 1) :
      f (coeff m (pderiv u P)) = coeff m (pderiv u Q) := by
    rw [coeff_partial,coeff_partial,map_nsmul,h _ (by rw [wt_inc,hu])]
  refine ⟨?_,h₁ (chain j 0) rfl⟩
  rw [A,A,coeff_add,coeff_add,map_add,h₁ (U j) rfl,coeff_sum,coeff_sum,map_sum]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  rw [coeff_X_mul',coeff_X_mul']
  split
  · rename_i hi
    have hw : weight (m - Finsupp.single (chain j i.castSucc) 1) + wt (chain j i.castSucc) =
        weight m := Finsupp.weight_sub_single_add (Finsupp.mem_support_iff.mp hi)
    have hs : wt (chain j i.succ) = wt (chain j i.castSucc) + 1 := rfl
    rw [coeff_partial,coeff_partial,map_nsmul,h _ (by rw [wt_inc,hs,← add_assoc,hw])]
  · exact map_zero _

theorem step_zero (j : J) (P : Poly J K N) (m : Mon J N)
    (h : ∀ v : Mon J N, weight v = weight m + 1 → coeff v P = 0) :
    coeff m (A j P) = 0 ∧ coeff m (B j P) = 0 := by
  have he := coeff_step j P 0 m (AddMonoidHom.id K) (fun v hv => by
    rw [coeff_zero]; exact h v hv)
  simpa [A,B] using he

theorem triangular (j : J) (P : Poly J K N) (m : Mon J N) (hm : deg P ≤ weight m) :
    coeff m (A j P) = 0 ∧ coeff m (B j P) = 0 := by
  apply step_zero
  intro v hv
  refine MvPolynomial.notMem_support_iff.mp ?_
  intro he
  have hle : weight v ≤ deg P := Finset.le_sup (f := weight) he
  omega

theorem extract (j : J) (P : Poly J K N) (m : Mon J N)
    (hm : weight m + 1 = deg P) :
    coeff m (A j P) = coeff m (A j (top P)) ∧ coeff m (B j P) = coeff m (B j (top P)) := by
  refine coeff_step j P (top P) m (AddMonoidHom.id K) ?_
  intro v hv
  rw [top,coeff_weightedHomogeneousComponent,if_pos (hv.trans hm)]
  rfl

theorem off_top (j : J) (P : Poly J K N) (m : Mon J N)
    (hm : weight m + 1 ≠ deg P) :
    coeff m (A j (top P)) = 0 ∧ coeff m (B j (top P)) = 0 := by
  apply step_zero
  intro v hv
  rw [top,coeff_weightedHomogeneousComponent,if_neg (fun he => hm (hv.symm.trans he))]

theorem constant_step (j : J) (P : Poly J K N) (m : Mon J N) (f : K →+ K)
    (h : ∀ v : Mon J N, weight v = deg P → f (coeff v P) = 0)
    (hm : weight m + 1 = deg P) :
    f (coeff m (A j P)) = 0 ∧ f (coeff m (B j P)) = 0 := by
  have he := coeff_step j P 0 m f (fun v hv => by rw [coeff_zero]; exact h v (hv.trans hm))
  simpa [A,B] using he

end SliceTop
#print axioms SliceTop.coeff_partial
#print axioms SliceTop.coeff_step
#print axioms SliceTop.triangular
#print axioms SliceTop.extract
#print axioms SliceTop.off_top
#print axioms SliceTop.constant_step
