import SliceRelation

/-!
# Elimination of the highest weighted part of a formal relation

For each coordinate j, the variables are U and a chain V, P₂, …, P_{N+1}.
The two residue operators are A and B. Commuting a chain partial with A
produces the next partial. Once all partials vanish, the weighted Euler
identity annihilates every component of positive weight in characteristic zero.
-/
noncomputable section
open MvPolynomial Finset
namespace SliceTop
set_option maxHeartbeats 1600000

abbrev Slot (J : Type*) (N : ℕ) := J × Option (Fin (N+1))

variable {J K : Type*} {N : ℕ} [Field K]

def wt : Slot J N → ℕ
  | (_,none) => 1
  | (_,some i) => i.val + 1

theorem wt_pos (s : Slot J N) : 0 < wt s := by
  rcases s with ⟨j,_|i⟩ <;> simp [wt]

abbrev Poly (J K : Type*) (N : ℕ) [Field K] := MvPolynomial (Slot J N) K

def U (j : J) : Slot J N := (j,none)
def chain (j : J) (i : Fin (N+1)) : Slot J N := (j,some i)

def A (j : J) (P : Poly J K N) : Poly J K N :=
  pderiv (U j) P + ∑ i : Fin N, X (chain j i.castSucc) * pderiv (chain j i.succ) P

def B (j : J) (P : Poly J K N) : Poly J K N := pderiv (chain j 0) P

theorem partial_comm {σ : Type*} (i j : σ) (P : MvPolynomial σ K) :
    pderiv i (pderiv j P) = pderiv j (pderiv i P) := by
  have h : ⁅(pderiv i : Derivation K (MvPolynomial σ K) (MvPolynomial σ K)),(pderiv (R := K) j)⁆ = 0 := by
    apply MvPolynomial.derivation_ext
    intro s
    rw [Derivation.commutator_apply, Derivation.zero_apply]
    have he (a b : σ) : pderiv a (pderiv b (X s : MvPolynomial σ K)) = 0 := by
      by_cases h : s = b
      · rw [h,pderiv_X_self,pderiv_one]
      · rw [pderiv_X_of_ne h,map_zero]
    rw [he,he,sub_zero]
  apply sub_eq_zero.mp
  rw [← Derivation.commutator_apply,h,Derivation.zero_apply]

theorem bracket (j : J) (i : Fin N) (P : Poly J K N) :
    pderiv (chain j i.castSucc) (A j P) =
      pderiv (chain j i.succ) P + A j (pderiv (chain j i.castSucc) P) := by
  let u := chain j i.castSucc
  have he : (∑ l : Fin N, pderiv u (X (chain j l.castSucc)) * pderiv (chain j l.succ) P) =
      pderiv (chain j i.succ) P := by
    rw [sum_eq_single i]
    · rw [show chain j i.castSucc = u from rfl,pderiv_X_self,one_mul]
    · intro l _ hl
      have hn : chain j l.castSucc ≠ u := by
        intro h
        exact hl ((Fin.castSucc_injective N) (Option.some.inj (congrArg Prod.snd h)))
      rw [pderiv_X_of_ne hn,zero_mul]
    · simp
  change pderiv u (A j P) = pderiv (chain j i.succ) P + A j (pderiv u P)
  unfold A
  rw [map_add,map_sum,partial_comm u (U j)]
  simp only [pderiv_mul,Finset.sum_add_distrib]
  rw [he]
  have hh (l : Fin N) := partial_comm u (chain j l.succ) P
  simp only [hh]
  abel

theorem partials (P : Poly J K N) (ha : ∀ j, A j P = 0) (hb : ∀ j, B j P = 0) :
    ∀ i, pderiv i P = 0 := by
  have hc (j : J) (i : Fin (N+1)) : pderiv (chain j i) P = 0 := by
    induction i using Fin.induction with
    | zero => exact hb j
    | succ i ih =>
      have h := bracket j i P
      rw [ha j,map_zero,ih,show A j (0 : Poly J K N) = 0 by simp [A],add_zero] at h
      exact h.symm
  rintro ⟨j,_|i⟩
  · have h := ha j
    simp only [A,hc,mul_zero,sum_const_zero,add_zero] at h
    exact h
  · exact hc j i

theorem eliminate [Fintype J] [CharZero K] {d : ℕ} (hd : 0 < d) (P : Poly J K N)
    (hw : P.IsWeightedHomogeneous wt d) (ha : ∀ j, A j P = 0) (hb : ∀ j, B j P = 0) : P = 0 := by
  have he := hw.sum_weight_X_mul_pderiv
  simp only [partials P ha hb,mul_zero,smul_zero,sum_const_zero,nsmul_eq_mul] at he
  exact (mul_eq_zero.mp he.symm).resolve_left (Nat.cast_ne_zero.mpr hd.ne')

def top (P : Poly J K N) : Poly J K N :=
  weightedHomogeneousComponent wt (SliceRelation.degree (Finsupp.weight wt) P) P

theorem no_top [Fintype J] [CharZero K] {L : Type*} [Field L] [Algebra K L]
    {ev : Poly J K N →ₐ[K] L} {P : Poly J K N}
    (h : SliceRelation.Minimal ev (Finsupp.weight wt) P)
    (hd : 0 < SliceRelation.degree (Finsupp.weight wt) P)
    (ha : ∀ j, A j (top P) = 0) (hb : ∀ j, B j (top P) = 0) : False := by
  have hz := eliminate hd (top P) (weightedHomogeneousComponent_isWeightedHomogeneous _ _) ha hb
  obtain ⟨m,hm,hu⟩ := h.unit
  have hc : coeff m (top P) = 1 := by
    rw [top,coeff_weightedHomogeneousComponent,if_pos (mem_filter.mp hm).2,hu]
  rw [hz,coeff_zero] at hc
  exact zero_ne_one hc

end SliceTop
#print axioms SliceTop.bracket
#print axioms SliceTop.partials
#print axioms SliceTop.eliminate
#print axioms SliceTop.no_top
