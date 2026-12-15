import SliceResidueRule

/-!
# Intertwining from the individual derivative rules

The coefficient rule and the generators suffice. For an index distinct
from the differentiated coordinate, every generator derivative is zero.
The first element of each chain is minus the logarithm of one minus the
coordinate. Thus the predecessor identity includes the dilogarithm.
-/
noncomputable section
open MvPolynomial Finset
open scoped Classical
namespace SliceTop
set_option maxHeartbeats 2400000

variable {J K k L : Type*} {N : ℕ} [Field k] [Field K] [Algebra k K]
    [Field L] [Algebra K L] [Algebra k L]
    (δ : J → Derivation k K K) (w : J → K)

theorem base_C {σ : Type*} (d : Derivation k K K) (c : K) :
    baseDiff d (C c : MvPolynomial σ K) = C (d c) := by
  apply MvPolynomial.ext
  intro m
  rw [coeff_base,coeff_C,coeff_C]
  split <;> simp

theorem base_X_mul {σ : Type*} (d : Derivation k K K) (s : σ) (P : MvPolynomial σ K) :
    baseDiff d (X s * P) = X s * baseDiff d P := by
  apply MvPolynomial.ext
  intro m
  rw [coeff_base,coeff_X_mul',coeff_X_mul']
  split
  · exact (coeff_base _ _ _).symm
  · exact map_zero _

theorem base_X {σ : Type*} (d : Derivation k K K) (s : σ) :
    baseDiff d (X s : MvPolynomial σ K) = 0 := by
  have h := base_X_mul d s (C (1 : K))
  rw [base_C,d.map_one_eq_zero,map_zero,mul_zero,map_one,mul_one] at h
  exact h

theorem total_C (j : J) (c : K) : total δ w j (C c : Poly J K N) = C (δ j c) := by
  simp [total,base_C,A,B]

theorem total_add (j : J) (P Q : Poly J K N) :
    total δ w j (P + Q) = total δ w j P + total δ w j Q := by
  have he : baseDiff (δ j) (P+Q) = baseDiff (δ j) P + baseDiff (δ j) Q := by
    apply MvPolynomial.ext
    intro m
    simp only [coeff_base,coeff_add,map_add]
  simp only [total,he,A,B,map_add,mul_add,Finset.sum_add_distrib]
  abel

theorem A_mul (j : J) (P Q : Poly J K N) : A j (P * Q) = A j P * Q + P * A j Q := by
  simp only [A,pderiv_mul,mul_add,add_mul,Finset.sum_add_distrib,Finset.sum_mul,Finset.mul_sum]
  have ht (i : Fin N) : X (chain j i.castSucc) * (P * pderiv (chain j i.succ) Q) =
      P * (X (chain j i.castSucc) * pderiv (chain j i.succ) Q) := by ring
  simp only [ht,mul_assoc]
  abel

theorem total_mul_X (j : J) (P : Poly J K N) (s : Slot J N) :
    total δ w j (P * X s) = total δ w j P * X s + P * total δ w j (X s) := by
  have he : baseDiff (δ j) (P * X s) = baseDiff (δ j) P * X s := by
    rw [mul_comm,base_X_mul,mul_comm]
  simp only [total,he,base_X,A_mul,B,pderiv_mul]
  ring

theorem total_U (j i : J) :
    total δ w j (X (U i) : Poly J K N) = if i = j then C (w j)⁻¹ else 0 := by
  by_cases h : i = j
  · subst i
    simp [total,A,B,base_X,U,chain]
  · simp [total,A,B,base_X,U,chain,h]

theorem total_V (j i : J) :
    total δ w j (X (chain i 0) : Poly J K N) = if i = j then C (1-w j)⁻¹ else 0 := by
  by_cases h : i = j
  · subst i
    simp [total,A,B,base_X,U,chain,Ne.symm (Fin.succ_ne_zero _)]
  · simp [total,A,B,base_X,U,chain,h]

theorem total_chain (j i : J) (l : Fin N) :
    total δ w j (X (chain i l.succ)) =
      if i = j then C (w j)⁻¹ * X (chain i l.castSucc) else 0 := by
  by_cases h : i = j
  · subst i
    simp only [total,A,B,base_X]
    rw [sum_eq_single l]
    · simp [U,chain]
    · intro a _ ha
      have hn : chain j l.succ ≠ chain j a.succ := by
        intro h
        exact ha ((Fin.succ_injective N) (Option.some.inj (congrArg Prod.snd h.symm)))
      rw [pderiv_X_of_ne hn,mul_zero]
    · simp
  · simp [total,A,B,base_X,U,chain,h]

variable (target : J → Derivation k L L) (v : Slot J N → L)

structure Rules : Prop where
  base : ∀ j c, target j (algebraMap K L c) = algebraMap K L (δ j c)
  log : ∀ j i, target j (v (U i)) = if i = j then algebraMap K L (w j)⁻¹ else 0
  first : ∀ j i, target j (v (chain i 0)) = if i = j then algebraMap K L (1-w j)⁻¹ else 0
  next : ∀ j i (l : Fin N), target j (v (chain i l.succ)) =
    if i = j then algebraMap K L (w j)⁻¹ * v (chain i l.castSucc) else 0

variable {δ w target v}

theorem Rules.generator (h : Rules δ w target v) (j : J) (s : Slot J N) :
    aeval v (total δ w j (X s)) = target j (v s) := by
  rcases s with ⟨i,_|a⟩
  · change aeval v (total δ w j (X (U i))) = target j (v (U i))
    rw [total_U,h.log]
    split <;> simp
  · change aeval v (total δ w j (X (chain i a))) = target j (v (chain i a))
    induction a using Fin.cases with
    | zero => rw [total_V,h.first]; split <;> simp
    | succ l => rw [total_chain,h.next]; split <;> simp

theorem Rules.intertwine (h : Rules δ w target v) (j : J) (P : Poly J K N) :
    aeval v (total δ w j P) = target j (aeval v P) := by
  induction P using MvPolynomial.induction_on with
  | C c => rw [total_C,aeval_C,aeval_C,h.base]
  | add P Q hp hq => rw [total_add,map_add,hp,hq,map_add,map_add]
  | mul_X P s ih =>
    rw [total_mul_X,map_add,map_mul,map_mul,ih,h.generator,map_mul,aeval_X,Derivation.leibniz]
    simp only [smul_eq_mul]
    ring

theorem Rules.independent [Fintype J] [CharZero K] (h : Rules δ w target v)
    (hr : ∀ j, ResidueRule (δ j) (w j)) : AlgebraicIndependent K v :=
  algebraicIndependent_iff_injective_aeval.mpr
    (injective δ w (aeval v) target h.intertwine hr)

/-- Algebraic independence from rational presentations of the coordinates
and derivative identities on the individual logarithms and polylogarithms. -/
theorem rational [Fintype J] [CharZero K]
    (F : J → Type*) [∀ j, Field (F j)] [∀ j, CharZero (F j)]
    (e : ∀ j, RatFunc (F j) ≃+* K)
    (hC : ∀ j c, δ j (e j (RatFunc.C c)) = 0) (hX : ∀ j, δ j (e j RatFunc.X) = 1)
    (h : Rules δ (fun i => e i RatFunc.X) target v) : AlgebraicIndependent K v :=
  h.independent (fun j => SliceResidue.residueRule (e j) (δ j) (hC j) (hX j))

end SliceTop
#print axioms SliceTop.total_mul_X
#print axioms SliceTop.Rules.generator
#print axioms SliceTop.Rules.intertwine
#print axioms SliceTop.Rules.independent
#print axioms SliceTop.rational
