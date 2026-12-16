import ArithmeticLocalization
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Tactic

/-!
The rank calculation in §§2–3, using the fixed-cutoff specialization
of arithmetic localization instead of another counting argument.
-/
open MvPolynomial ArithmeticLocalization
open scoped Classical
noncomputable section
namespace CommonPrimeCutoff

variable {ι J A : Type} [Fintype ι]

/-- The coordinates in the paper use ord_p(p)=1. -/
def orders (prime : ι → ℕ) (x : ℚ) : Point ι :=
  Sum.elim (fun i => (padicValRat (prime i) x : ℝ))
    (fun i => (padicValRat (prime i) (1-x) : ℝ))

theorem orders_locus (prime : ι → ℕ) (hp : ∀ i, (prime i).Prime)
    {x : ℚ} (hx : x ≠ 0) (hx' : x ≠ 1) : locus Finset.univ (orders prime x) := by
  intro i _
  letI : Fact (prime i).Prime := ⟨hp i⟩
  have he : x + (1-x) = 1 := by ring
  by_cases h : padicValRat (prime i) x = padicValRat (prime i) (1-x)
  · exact .inr (.inr (by simp [orders,h]))
  have e := padicValRat.add_eq_min (by rw [he]; norm_num) hx (sub_ne_zero.mpr (Ne.symm hx')) h
  rw [he,padicValRat.one] at e
  rcases le_total (padicValRat (prime i) x) (padicValRat (prime i) (1-x)) with h'|h'
  · rw [min_eq_left h'] at e; exact .inl (by simp [orders,← e])
  · rw [min_eq_right h'] at e; exact .inr (.inl (by simp [orders,← e]))

def left (p : MvPolynomial ι ℝ) : Poly ι := rename Sum.inl p

def affine (F : ι → MvPolynomial ι ℝ) : Poly ι :=
  ∑ i, X (.inr i) * left (F i)

omit [Fintype ι] in
theorem left_eval (p : MvPolynomial ι ℝ) (z : Point ι) :
    eval z (left p) = eval (z ∘ Sum.inl) p := eval_rename ..

theorem left_zero {p : MvPolynomial ι ℝ} (h : left p ∈ relations Finset.univ) :
    p = 0 := by
  apply MvPolynomial.funext
  intro u
  let z : Point ι := Sum.elim u (fun _ => 0)
  have hz : locus Finset.univ z := fun _ _ => .inr (.inl rfl)
  have he := eval_zero hz h
  rw [left_eval] at he
  rw [map_zero]; exact he

/-- The cubic ideal contains no nonzero form linear in the second
valuation vector. No genericity assumption on its first vector is needed. -/
theorem affine_zero {F : ι → MvPolynomial ι ℝ}
    (h : affine F ∈ relations Finset.univ) : ∀ i, F i = 0 := by
  intro i
  have he : X i * F i = 0 := by
    apply MvPolynomial.funext
    intro u
    let z : Point ι := Sum.elim u (fun j => if j = i then u j else 0)
    have hz : locus Finset.univ z := by
      intro j _
      by_cases e : j = i
      · exact .inr (.inr (by simp [z,e]))
      · exact .inr (.inl (by simp [z,e]))
    have v := eval_zero hz h
    simp only [affine,map_sum,map_mul,eval_X,left_eval] at v
    rw [Finset.sum_eq_single i] at v
    · rw [map_zero,map_mul,eval_X]
      simpa [z,Function.comp_def] using v
    · intro j _ hji; simp [z,hji]
    · simp
  exact (mul_eq_zero.mp he).resolve_left (X_ne_zero i)

theorem affine_degree {n : ℕ} {F : ι → MvPolynomial ι ℝ}
    (h : ∀ i, (F i).totalDegree < n) : (affine F).totalDegree ≤ n := by
  apply totalDegree_finsetSum_le
  intro i _
  refine (totalDegree_mul ..).trans ?_
  rw [totalDegree_X]
  have he := totalDegree_rename_le (Sum.inl : ι → ι ⊕ ι) (F i)
  have hi := h i
  unfold left; omega

/-- The matrix row indexed by none is the constant 1. The other rows
are the odd real periods in the application. -/
def ExactAt [Fintype J] (n : ℕ) (z : A → Point ι) (f : A → J → ℝ) : Prop :=
  ∀ P : Option J → Poly ι, (∀ j, (P j).totalDegree ≤ n) →
    (∀ a, eval (z a) (P none) + ∑ j, f a j * eval (z a) (P (some j)) = 0) →
      ∀ j, P j ∈ relations Finset.univ

theorem rank [Fintype J] {n : ℕ} {z : A → Point ι} {f : A → J → ℝ}
    (hex : ExactAt n z f) (F : ι → MvPolynomial ι ℝ) (H : J → MvPolynomial ι ℝ)
    (hF : ∀ i, (F i).totalDegree < n) (hH : ∀ j, (H j).totalDegree ≤ n)
    (h : ∀ a, (∑ i, z a (.inr i) * eval (z a ∘ Sum.inl) (F i)) +
      ∑ j, f a j * eval (z a ∘ Sum.inl) (H j) = 0) :
    (∀ i, F i = 0) ∧ ∀ j, H j = 0 := by
  let P : Option J → Poly ι := fun j => Option.elim j (affine F) (fun k => left (H k))
  have hd : ∀ j, (P j).totalDegree ≤ n := by
    rintro (_|j)
    · exact affine_degree hF
    · exact (totalDegree_rename_le _ _).trans (hH j)
  have hh := hex P hd (by
    intro a
    change eval _ (affine F) + ∑ j, f a j * eval _ (left (H j)) = 0
    simpa only [affine,map_sum,map_mul,eval_X,left_eval] using h a)
  exact ⟨affine_zero (hh none),fun j => left_zero (hh (some j))⟩

section Brackets
variable [LinearOrder ι]

/-- The column (u_i v_j - u_j v_i) u^tail, with i the minimum index. -/
@[ext] structure Bracket (ι : Type) [LinearOrder ι] where
  i : ι
  j : ι
  tail : ι →₀ ℕ
  lt : i < j
  least : ∀ k, tail k ≠ 0 → i ≤ k

def exponent (b : Bracket ι) := Finsupp.single b.i 1 + b.tail

omit [Fintype ι] in
theorem minimum (b : Bracket ι) (k : ι) (hk : exponent b k ≠ 0) : b.i ≤ k := by
  by_cases h : b.i = k
  · exact h.le
  apply b.least
  simpa [exponent,Finsupp.single_apply,h] using hk

omit [Fintype ι] in
theorem positive (b : Bracket ι) : exponent b b.i ≠ 0 := by simp [exponent]

omit [Fintype ι] in
theorem distinguish {a b : Bracket ι} (hj : b.j = a.j) (he : exponent b = exponent a) :
    b = a := by
  have hi : b.i = a.i := le_antisymm
    (minimum b a.i (he.symm ▸ positive a)) (minimum a b.i (he ▸ positive b))
  unfold exponent at he
  rw [hi] at he
  exact Bracket.ext hi hj (add_left_cancel he)

def entry (b : Bracket ι) (c : ℝ) (k : ι) : MvPolynomial ι ℝ :=
  (if b.j = k then monomial (exponent b) c else 0) -
  (if b.i = k then monomial (Finsupp.single b.j 1 + b.tail) c else 0)

omit [Fintype ι] in
theorem read_entry (a b : Bracket ι) (c : ℝ) :
    coeff (exponent a) (entry b c a.j) = if b = a then c else 0 := by
  have minus : coeff (exponent a)
      (if b.i = a.j then monomial (Finsupp.single b.j 1 + b.tail) c else
       (0 : MvPolynomial ι ℝ)) = 0 := by
    split
    next h =>
      have lt : a.i < b.i := h.symm ▸ a.lt
      have ne : b.j ≠ a.i := (lt.trans b.lt).ne'
      have ht : b.tail a.i = 0 := by
        by_contra he
        exact lt.not_ge (b.least a.i he)
      have hne : Finsupp.single b.j 1 + b.tail ≠ exponent a := by
        intro eq
        apply positive a
        rw [← eq]
        simp [ne,ht]
      simp [coeff_monomial,hne]
    next => simp
  rw [entry,coeff_sub,minus,sub_zero]
  by_cases e : b = a
  · subst b; simp [coeff_monomial]
  · by_cases h : b.j = a.j
    · have ne : exponent b ≠ exponent a := fun he => e (distinguish h he)
      simp [e,h,coeff_monomial,ne]
    simp [e,h]

def rows (S : Finset (Bracket ι)) (c : Bracket ι → ℝ) (k : ι) :=
  ∑ b ∈ S, entry b (c b) k

omit [Fintype ι] in
theorem recover (S : Finset (Bracket ι)) (c : Bracket ι → ℝ)
    (h : ∀ i, rows S c i = 0) : ∀ a ∈ S, c a = 0 := by
  intro a ha
  have e := congrArg (coeff (exponent a)) (h a.j)
  simpa [rows,coeff_sum,read_entry,ha] using e

theorem rank_brackets [Fintype J] {n : ℕ} {z : A → Point ι} {f : A → J → ℝ}
    (hex : ExactAt n z f) (S : Finset (Bracket ι)) (c : Bracket ι → ℝ)
    (H : J → MvPolynomial ι ℝ)
    (hF : ∀ i, (rows S c i).totalDegree < n) (hH : ∀ j, (H j).totalDegree ≤ n)
    (h : ∀ a, (∑ i, z a (.inr i) * eval (z a ∘ Sum.inl) (rows S c i)) +
      ∑ j, f a j * eval (z a ∘ Sum.inl) (H j) = 0) :
    (∀ a ∈ S, c a = 0) ∧ ∀ j, H j = 0 := by
  obtain ⟨hr,hs⟩ := rank hex _ _ hF hH h
  exact ⟨recover S c hr,hs⟩
end Brackets
end CommonPrimeCutoff
#print axioms CommonPrimeCutoff.orders_locus
#print axioms CommonPrimeCutoff.affine_zero
#print axioms CommonPrimeCutoff.rank_brackets
