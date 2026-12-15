import Mathlib

/-!
# A minimal polynomial relation in the local independence argument

The weight is a function on monomials. In the application it sums the
exponents with weights 1 for the logarithms and m for the m-th polylogarithm.
A triangular differentiation rule is needed only at and above the largest
weight present. No choice of a minimizing relation is an input.
-/
noncomputable section
namespace SliceRelation
open MvPolynomial
set_option maxHeartbeats 1500000

variable {σ K L : Type*} [Field K] [Field L] [Algebra K L]
    (ev : MvPolynomial σ K →ₐ[K] L) (w : (σ →₀ ℕ) → ℕ)

def degree (P : MvPolynomial σ K) : ℕ := P.support.sup w

def leading (P : MvPolynomial σ K) (n : ℕ) : Finset (σ →₀ ℕ) :=
  P.support.filter fun m => w m = n

structure Minimal (P : MvPolynomial σ K) : Prop where
  ne : P ≠ 0
  rel : ev P = 0
  unit : ∃ m ∈ leading w P (degree w P), coeff m P = 1
  least : ∀ Q, Q ≠ 0 → ev Q = 0 → degree w P ≤ degree w Q
  fewest : ∀ Q, Q ≠ 0 → ev Q = 0 → degree w Q = degree w P →
    (leading w P (degree w P)).card ≤ (leading w Q (degree w P)).card

theorem minimal_exists (h : ∃ P, P ≠ 0 ∧ ev P = 0) :
    ∃ P, Minimal ev w P := by
  classical
  have hn : ∃ n, ∃ P, P ≠ 0 ∧ ev P = 0 ∧ degree w P = n := by
    obtain ⟨P,hP,he⟩ := h
    exact ⟨_,P,hP,he,rfl⟩
  let n := Nat.find hn
  have hc : ∃ c, ∃ P, P ≠ 0 ∧ ev P = 0 ∧ degree w P = n ∧ (leading w P n).card = c := by
    obtain ⟨P,hP,he,hd⟩ := Nat.find_spec hn
    exact ⟨_,P,hP,he,hd,rfl⟩
  obtain ⟨P,hP,he,hd,ht⟩ := Nat.find_spec hc
  obtain ⟨m,hm,hwm⟩ := Finset.exists_mem_eq_sup P.support
    (Finset.nonempty_iff_ne_empty.mpr (mt support_eq_empty.mp hP)) w
  have hx := mem_support_iff.mp hm
  let a := (coeff m P)⁻¹
  have ha : a ≠ 0 := inv_ne_zero hx
  have hs := support_smul_eq ha P
  have hd' : degree w (a • P) = n := by unfold degree; rw [hs]; exact hd
  have ht' : leading w (a • P) n = leading w P n := by unfold leading; rw [hs]
  refine ⟨a • P,smul_ne_zero ha hP,by rw [map_smul,he,smul_zero],?_,?_,?_⟩
  · rw [hd',ht']
    refine ⟨m,Finset.mem_filter.mpr ⟨hm,hwm.symm.trans hd⟩,?_⟩
    rw [coeff_smul,smul_eq_mul]
    exact inv_mul_cancel₀ hx
  · intro Q hQ hrel
    rw [hd']
    exact Nat.find_min' hn ⟨Q,hQ,hrel,rfl⟩
  · intro Q hQ hrel hdeg
    rw [hd'] at hdeg ⊢
    rw [ht',ht]
    exact Nat.find_min' hc ⟨Q,hQ,hrel,hdeg,rfl⟩

variable {ev w} {P : MvPolynomial σ K}

theorem Minimal.positive (h : Minimal ev w P) (hw : ∀ m, w m = 0 → m = 0) :
    0 < degree w P := by
  classical
  by_contra! hz
  have he : P = C (coeff 0 P) := by
    apply MvPolynomial.ext
    intro m
    by_cases hm : m = 0
    · simp [hm]
    have hn : m ∉ P.support := fun hmem =>
      hm (hw m (Nat.eq_zero_of_le_zero ((Finset.le_sup (f := w) hmem).trans hz)))
    rw [notMem_support_iff.mp hn,coeff_C,if_neg (Ne.symm hm)]
  have hzero := h.rel
  rw [he,show C (coeff 0 P) = algebraMap K (MvPolynomial σ K) (coeff 0 P) from rfl,
    AlgHom.commutes] at hzero
  have hx : coeff 0 P = 0 := (map_eq_zero_iff _ (algebraMap K L).injective).mp hzero
  exact h.ne (he.trans (by rw [hx,map_zero]))

variable {k : Type*} [Field k] [Algebra k K] [Algebra k L]
    (D : MvPolynomial σ K → MvPolynomial σ K)
    (δ : Derivation k K K) (δL : Derivation k L L)
    (intertwine : ∀ Q, ev (D Q) = δL (ev Q))
    (triangular : ∀ Q m, degree w Q ≤ w m → coeff m (D Q) = δ (coeff m Q))

include intertwine triangular in
theorem Minimal.formal_zero (h : Minimal ev w P) : D P = 0 := by
  classical
  by_contra hn
  have he : ev (D P) = 0 := by rw [intertwine,h.rel,map_zero]
  have hd : degree w (D P) = degree w P := by
    apply le_antisymm _ (h.least _ hn he)
    refine Finset.sup_le fun m hm => ?_
    by_contra! hlt
    have hm' : m ∉ P.support := fun hmem => hlt.not_ge (Finset.le_sup (f := w) hmem)
    apply mem_support_iff.mp hm
    rw [triangular P m hlt.le,notMem_support_iff.mp hm',map_zero]
  have hsub : leading w (D P) (degree w P) ⊂ leading w P (degree w P) := by
    constructor
    · intro m hm
      obtain ⟨hs,hwt⟩ := Finset.mem_filter.mp hm
      refine Finset.mem_filter.mpr ⟨mem_support_iff.mpr ?_,hwt⟩
      intro hzero
      apply mem_support_iff.mp hs
      rw [triangular P m hwt.ge,hzero,map_zero]
    · obtain ⟨m,hm,hc⟩ := h.unit
      intro hle
      apply mem_support_iff.mp (Finset.mem_filter.mp (hle hm)).1
      rw [triangular P m (Finset.mem_filter.mp hm).2.ge,hc,Derivation.map_one_eq_zero]
  exact (Finset.card_lt_card hsub).not_ge (h.fewest _ hn he hd)


/-- A single minimizing polynomial works simultaneously for every
derivation, and all leading coefficients belong to their common constants. -/
theorem common_relation {ι : Type*} (a : σ → ℕ) (ha : ∀ i, 0 < a i)
    (total : ι → MvPolynomial σ K → MvPolynomial σ K)
    (base : ι → Derivation k K K) (target : ι → Derivation k L L)
    (eval_diff : ∀ i Q, ev (total i Q) = target i (ev Q))
    (top_diff : ∀ i Q m, degree (Finsupp.weight a) Q ≤ Finsupp.weight a m →
      coeff m (total i Q) = base i (coeff m Q))
    (h : ∃ Q, Q ≠ 0 ∧ ev Q = 0) :
    ∃ R, Minimal ev (Finsupp.weight a) R ∧ 0 < degree (Finsupp.weight a) R ∧
      (∀ i, total i R = 0) ∧
      ∀ i m, Finsupp.weight a m = degree (Finsupp.weight a) R →
        base i (coeff m R) = 0 := by
  obtain ⟨R,hR⟩ := minimal_exists ev (Finsupp.weight a) h
  have hw (m : σ →₀ ℕ) (hm : Finsupp.weight a m = 0) : m = 0 := by
    ext s
    by_contra hs
    exact (ha s).not_ge ((Finsupp.le_weight_of_ne_zero' a (f := m) hs).trans hm.le)
  have hz (i : ι) : total i R = 0 :=
    hR.formal_zero (total i) (base i) (target i) (eval_diff i) (top_diff i)
  refine ⟨R,hR,hR.positive hw,hz,?_⟩
  intro i m hm
  rw [← top_diff i R m hm.ge,hz,coeff_zero]

end SliceRelation
#print axioms SliceRelation.minimal_exists
#print axioms SliceRelation.Minimal.positive
#print axioms SliceRelation.Minimal.formal_zero
#print axioms SliceRelation.common_relation
