import SliceTopEvaluation

/-!
# Adjoining free totals and comparing triangular corrections

A grid may be changed by an invertible linear substitution before evaluation.
Triangularity is expressed by formal partial derivatives, so a correction may
contain terms involving logarithms and any polylogarithms of lower weight.
-/
noncomputable section
open MvPolynomial Finset
open scoped Classical
namespace SliceTop
set_option maxHeartbeats 2000000

variable {J I S k L : Type*} {N : ℕ} [Field k] [Field L] [Algebra k L]

def Determines (T : Set (J → k)) : Prop :=
  ∀ P : MvPolynomial J k, (∀ t ∈ T, eval t P = 0) → P = 0

theorem determines_box (T : J → Set k) (h : ∀ i, (T i).Infinite) :
    Determines (Set.pi Set.univ T) := by
  intro P hP
  exact MvPolynomial.funext_set T h (fun x hx => by rw [hP x hx,map_zero])

theorem Determines.change {T : Set (J → k)} (h : Determines T)
    (f : S → MvPolynomial J k) (hf : Function.Injective (bind₁ f)) :
    Determines ((fun t i => eval t (f i)) '' T) := by
  intro P hP
  apply hf
  rw [map_zero]
  apply h
  intro t ht
  change eval t (eval₂ C f P) = 0
  rw [← eval_assoc]
  exact hP _ ⟨t,ht,rfl⟩

theorem Determines.adjoin [Infinite k] {T : Set (J → k)} (h : Determines T)
    {v : S → L} (hv : AlgebraicIndependent k v) (P : MvPolynomial (J ⊕ S) k)
    (he : ∀ t ∈ T, aeval (Sum.elim (algebraMap k L ∘ t) v) P = 0) : P = 0 := by
  apply MvPolynomial.funext_set (fun _ => Set.univ) (fun _ => Set.infinite_univ)
  intro x _
  let u := fun i => x (.inr i)
  let g : J ⊕ S → MvPolynomial J k := Sum.elim X (C ∘ u)
  have hz : eval₂ C g P = 0 := by
    apply h
    intro t ht
    let f : J ⊕ S → MvPolynomial S k := Sum.elim (C ∘ t) X
    have hh : bind₁ f P = 0 := by
      apply algebraicIndependent_iff.mp hv
      rw [← AlgHom.comp_apply, aeval_comp_bind₁]
      have hx : (fun i => aeval v (f i)) = Sum.elim (algebraMap k L ∘ t) v := by
        funext i
        cases i <;> simp [f]
      rw [hx, he t ht]
    have hh' : eval u (eval₂ C f P) = 0 := by
      change eval u (bind₁ f P) = 0
      rw [hh,map_zero]
    rw [← eval_assoc] at hh' ⊢
    have eq : eval t ∘ g = eval u ∘ f := by
      funext i
      cases i <;> simp [f,g]
    rw [eq,hh']
  let t := fun i => x (.inl i)
  have hh : eval t (eval₂ C g P) = 0 := by rw [hz,map_zero]
  rw [← eval_assoc] at hh
  have eq : eval t ∘ g = x := by
    funext i
    cases i <;> simp [t,u,g]
  rw [eq] at hh
  rw [hh,map_zero]

structure Triangular (s : I → S) (m : I → ℕ) (f : I → MvPolynomial S k) : Prop where
  diagonal : ∀ i, pderiv (s i) (f i) ≠ 0
  lower : ∀ j i, i ≠ j → m i ≤ m j → pderiv (s j) (f i) = 0

theorem Triangular.cancel [Fintype I] {s : I → S} {m : I → ℕ} {f : I → MvPolynomial S k}
    (hf : Triangular s m f) {Q : MvPolynomial S k} {P : I → MvPolynomial S k}
    (hQ : ∀ j, pderiv (s j) Q = 0) (hP : ∀ j i, pderiv (s j) (P i) = 0)
    (h : Q + ∑ i, f i * P i = 0) : Q = 0 ∧ ∀ i, P i = 0 := by
  have hall : ∀ i, P i = 0 := by
    by_contra! hne
    let t := univ.filter (fun i => P i ≠ 0)
    obtain ⟨i,hi⟩ := hne
    obtain ⟨j,hj,hm⟩ := t.exists_max_image m ⟨i, mem_filter.mpr ⟨mem_univ _,hi⟩⟩
    have hn := (mem_filter.mp hj).2
    have d := congrArg (fun R => pderiv (s j) R) h
    simp only [map_add,map_sum,pderiv_mul,hQ,hP,mul_zero,add_zero,zero_add,map_zero] at d
    rw [sum_eq_single j] at d
    · exact mul_ne_zero (hf.diagonal j) hn d
    · intro a ha hne
      by_cases h0 : P a = 0
      · rw [h0,mul_zero]
      rw [hf.lower j a hne (hm a (mem_filter.mpr ⟨ha,h0⟩)),zero_mul]
    · simp
  refine ⟨?_,hall⟩
  simpa [hall] using h

inductive Face | a | b | c
abbrev Totals (J k : Type*) [Field k] := MvPolynomial (J × Face) k
abbrev Free (J k : Type*) (N : ℕ) [Field k] := MvPolynomial (J ⊕ Slot J N) k

def affine (a b : J → k) : J × Face → Free J k N
  | (j,.a) => X (.inl j) + C (a j) + X (.inr (U j))
  | (j,.b) => X (.inl j) + C (b j) - X (.inr (chain j 0))
  | (j,.c) => X (.inl j)

def pull (a b : J → k) : Totals J k →ₐ[k] Free J k N := bind₁ (affine a b)

theorem pull_injective (a b : J → k) : Function.Injective (pull (N := N) a b) := by
  let inv : J ⊕ Slot J N → Totals J k := Sum.elim (fun j => X (j, Face.c)) (fun p =>
    match p.2 with
    | none => X (p.1,Face.a) - X (p.1,Face.c) - C (a p.1)
    | some _ => X (p.1,Face.c) + C (b p.1) - X (p.1,Face.b))
  have he : (aeval inv).comp (pull a b) = AlgHom.id k (Totals J k) := by
    apply MvPolynomial.algHom_ext
    rintro ⟨j,_|_|_⟩ <;> simp [pull,affine,inv,U,chain]
  apply Function.LeftInverse.injective (g := aeval inv)
  intro P
  exact AlgHom.congr_fun he P

def lead (j : J) (l : Fin N) : J ⊕ Slot J N := .inr (chain j l.succ)

theorem pull_partial (a b : J → k) (j : J) (l : Fin N) (P : Totals J k) :
    pderiv (lead j l) (pull a b P) = 0 := by
  induction P using MvPolynomial.induction_on with
  | C c => simp [pull]
  | add P Q hp hq => simp [hp,hq]
  | mul_X P s ih =>
    rw [map_mul,pderiv_mul,ih]
    rcases s with ⟨i,_|_|_⟩ <;>
      simp [pull,affine,lead,U,chain,Ne.symm (Fin.succ_ne_zero _)]

def values {A : Type*} [CommRing A] [Algebra k A] (a b t : J → k) (v : Slot J N → A) : J × Face → A
  | (j,.a) => algebraMap k A (t j) + algebraMap k A (a j) + v (U j)
  | (j,.b) => algebraMap k A (t j) + algebraMap k A (b j) - v (chain j 0)
  | (j,.c) => algebraMap k A (t j)

theorem pull_aeval (a b t : J → k) (v : Slot J N → L) (P : Totals J k) :
    aeval (Sum.elim (algebraMap k L ∘ t) v) (pull a b P) = aeval (values a b t v) P := by
  rw [pull, ← AlgHom.comp_apply, aeval_comp_bind₁]
  have he : (fun i => aeval (Sum.elim (algebraMap k L ∘ t) v) (affine a b i)) =
      values a b t v := by
    funext i
    rcases i with ⟨j,_|_|_⟩ <;> simp [affine,values]
  rw [he]

theorem compare [Infinite k] [Fintype I] {T : Set (J → k)} (hT : Determines T)
    {v : Slot J N → L} (hv : AlgebraicIndependent k v)
    {c : I → J} {r : I → Fin N} {f : I → Free J k N}
    (hf : Triangular (fun i => lead (c i) (r i)) (fun i => (r i).val) f)
    (a b : J → k) (Q : Totals J k) (P : I → Totals J k)
    (h : ∀ t ∈ T, aeval (values a b t v) Q +
      ∑ i, aeval (Sum.elim (algebraMap k L ∘ t) v) (f i) *
        aeval (values a b t v) (P i) = 0) :
    Q = 0 ∧ ∀ i, P i = 0 := by
  have hz : pull a b Q + ∑ i, f i * pull a b (P i) = 0 := by
    apply hT.adjoin hv
    intro t ht
    simp only [map_add,map_sum,map_mul,pull_aeval]
    exact h t ht
  obtain ⟨hq,hp⟩ := hf.cancel (fun j => pull_partial a b (c j) (r j) Q)
    (fun j i => pull_partial a b (c j) (r j) (P i)) hz
  have inj := pull_injective (N := N) a b
  exact ⟨inj (hq.trans (map_zero _).symm),fun i => inj ((hp i).trans (map_zero _).symm)⟩

end SliceTop
#print axioms SliceTop.Determines.adjoin
#print axioms SliceTop.Determines.change
#print axioms SliceTop.Triangular.cancel
#print axioms SliceTop.pull_injective
#print axioms SliceTop.pull_partial
#print axioms SliceTop.compare
