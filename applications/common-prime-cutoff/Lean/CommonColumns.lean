import CommonGrid
/-! Full column rank in the exact indexing of Proposition 2.1.
Use J for the odd weights and T j for their allowed multiset tails.
One can also use any subsets and any smaller tail degrees. -/
open MvPolynomial ArithmeticLocalization
open scoped Classical
noncomputable section
namespace CommonPrimeCutoff
variable {ι J A : Type} [LinearOrder ι] [Fintype ι] [Fintype J]

abbrev Column (S : Finset (Bracket ι)) (T : J → Finset (ι →₀ ℕ)) :=
  ↥S ⊕ (Σ j, ↥(T j))

def value (S : Finset (Bracket ι)) (T : J → Finset (ι →₀ ℕ))
    (u v : ι → ℝ) (w : J → ℝ) : Column S T → ℝ
  | .inl b => (u b.val.i * v b.val.j - u b.val.j * v b.val.i) *
      b.val.tail.prod (fun i e => u i ^ e)
  | .inr ⟨j,d⟩ => w j * d.val.prod (fun i e => u i ^ e)

omit [Fintype ι] in
/-- The rank hypothesis in span_of_tests for the valuation and
period columns. A change of sign in the first family can be absorbed
into the corresponding test functionals. -/
theorem full_rank_of_test (prime : ι → ℕ)
    (x : A → ℚ)
    (w : A → J → ℝ) (m : ℕ)
    (S : Finset (Bracket ι))
    (test : ∀ (c : Bracket ι → ℝ) (H : J → MvPolynomial ι ℝ), (∀ j, (H j).totalDegree ≤ m+2) →
    (∀ a, let u := orders prime (x a) ∘ Sum.inl
              let v := orders prime (x a) ∘ Sum.inr
              (∑ b ∈ S, c b * (u b.i * v b.j - u b.j * v b.i) *
               b.tail.prod (fun i e => u i ^ e)) +
                ∑ j, w a j * eval u (H j) = 0) →
    (∀ b ∈ S, c b = 0) ∧ ∀ j, H j = 0)
    (T : J → Finset (ι →₀ ℕ)) (ht : ∀ j, ∀ d ∈ T j, (d.sum fun _ e => e) ≤ m+2)
    (c : Column S T → ℝ)
    (h : ∀ a, ∑ i, c i * value S T (orders prime (x a) ∘ Sum.inl)
        (orders prime (x a) ∘ Sum.inr) (w a) i = 0) : c = 0 := by
  let C : Bracket ι → ℝ := fun b => if hb : b ∈ S then c (.inl ⟨b,hb⟩) else 0
  let H : J → MvPolynomial ι ℝ := fun j =>
    ∑ d : T j, monomial d.val (c (.inr ⟨j,d⟩))
  have hd (j : J) : (H j).totalDegree ≤ m+2 := by
    apply totalDegree_finsetSum_le
    exact fun d _ => (totalDegree_monomial_le ..).trans (ht j d.val d.property)
  have eq : (∀ b ∈ S, C b = 0) ∧ ∀ j, H j = 0 := by
    apply test C H hd
    intro a
    dsimp only
    rw [← Finset.sum_coe_sort S]
    have ha := h a
    rw [Fintype.sum_sum_type,Fintype.sum_sigma] at ha
    simp only [H,map_sum,eval_monomial,Finset.mul_sum,C,dif_pos (Subtype.property _)]
    simp only [value] at ha
    convert ha using 2
    · exact Finset.sum_congr rfl fun b _ => by ring
    · exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun d _ => by ring
  funext i
  rcases i with b|⟨j,d⟩
  · simpa [C,b.property] using eq.1 b.val b.property
  · have e := congrArg (coeff d.val) (eq.2 j)
    simpa [H,coeff_sum,coeff_monomial,Subtype.val_inj] using e

theorem full_rank (prime : ι → ℕ) (hp : ∀ i, (prime i).Prime)
    (x : A → ℚ) (hx : ∀ a, x a ≠ 0 ∧ x a ≠ 1)
    (w : A → J → ℝ) (m : ℕ) (hg : Covers (data prime x w) Finset.univ (m+2))
    (S : Finset (Bracket ι)) (hs : ∀ b ∈ S, (b.tail.sum fun _ d => d) ≤ m)
    (T : J → Finset (ι →₀ ℕ)) (ht : ∀ j, ∀ d ∈ T j, (d.sum fun _ e => e) ≤ m+2)
    (c : Column S T → ℝ)
    (h : ∀ a, ∑ i, c i * value S T (orders prime (x a) ∘ Sum.inl)
        (orders prime (x a) ∘ Sum.inr) (w a) i = 0) : c = 0 :=
  full_rank_of_test prime x w m S (column_test prime hp x hx w m hg S hs) T ht c h

end CommonPrimeCutoff
#print axioms CommonPrimeCutoff.full_rank_of_test
#print axioms CommonPrimeCutoff.full_rank
