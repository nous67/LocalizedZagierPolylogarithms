import CommonPrimeCutoff
import LocalizationCriterion

/-! The common-cutoff specialization of the grid criterion and the
descent from real functional tests to rational indecomposables. -/
open MvPolynomial ArithmeticLocalization Module
open scoped Classical
noncomputable section
namespace CommonPrimeCutoff

variable {ι A J : Type} [Fintype ι] [Fintype J]

def observation (w : J → ℝ) : (Option J → ℝ) →ₗ[ℝ] (Unit → ℝ) where
  toFun u _ := u none + ∑ j, w j * u (some j)
  map_add' u v := by
    funext x; simp [mul_add,Finset.sum_add_distrib]; ring
  map_smul' c u := by
    funext x; simp [mul_add,Finset.mul_sum,mul_left_comm]

def data (prime : ι → ℕ) (x : A → ℚ) (w : A → J → ℝ) :
    Samples ι A (Option J) Unit :=
  ⟨fun a => orders prime (x a),fun a => observation (w a)⟩

theorem exactAt_of_grids (prime : ι → ℕ) (hp : ∀ i, (prime i).Prime)
    (x : A → ℚ) (hx : ∀ a, x a ≠ 0 ∧ x a ≠ 1)
    (w : A → J → ℝ) (n : ℕ) (hg : Covers (data prime x w) Finset.univ n) :
    ExactAt n (fun a => orders prime (x a)) w := by
  intro P hP h
  apply (exact_of_grids (fun a => orders_locus prime hp (hx a).1 (hx a).2) hg P hP).mp
  intro a
  funext j
  exact h a

section Wedge
variable [LinearOrder ι]

theorem entry_value (a : Bracket ι) (c : ℝ) (u v : ι → ℝ) :
    (∑ k, v k * eval u (entry a c k)) =
    c * (u a.i * v a.j - u a.j * v a.i) * a.tail.prod (fun i m => u i ^ m) := by
  simp only [entry,map_sub,mul_sub,Finset.sum_sub_distrib]
  simp [apply_ite,exponent,monomial_single_add,eval_monomial]
  ring

theorem rows_value (S : Finset (Bracket ι)) (c : Bracket ι → ℝ) (u v : ι → ℝ) :
    (∑ k, v k * eval u (rows S c k)) =
      ∑ a ∈ S, c a * (u a.i * v a.j - u a.j * v a.i) *
        a.tail.prod (fun i m => u i ^ m) := by
  simp only [rows,map_sum,Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ => entry_value a _ _ _

omit [Fintype ι] in
theorem rows_degree (S : Finset (Bracket ι)) (c : Bracket ι → ℝ) (m : ℕ)
    (hs : ∀ a ∈ S, (a.tail.sum fun _ d => d) ≤ m) (k : ι) :
    (rows S c k).totalDegree < m+2 := by
  apply Nat.lt_succ_of_le
  apply totalDegree_finsetSum_le
  intro a ha
  have hm (j : ι) :
      (monomial (Finsupp.single j 1 + a.tail) (c a)).totalDegree ≤ m+1 := by
    rw [monomial_single_add,pow_one]
    refine (totalDegree_mul ..).trans ?_
    rw [totalDegree_X,add_comm]
    exact Nat.add_le_add_right ((totalDegree_monomial_le ..).trans (hs a ha)) _
  apply (totalDegree_sub ..).trans
  apply max_le <;> split
  · exact hm _
  · simp
  · exact hm _
  · simp

/-- The actual column functions of Proposition 2.1. An upper bound
on the tail degree suffices, so this also covers all lower degrees. -/
theorem column_test (prime : ι → ℕ) (hp : ∀ i, (prime i).Prime)
    (x : A → ℚ) (hx : ∀ a, x a ≠ 0 ∧ x a ≠ 1)
    (w : A → J → ℝ) (m : ℕ) (hg : Covers (data prime x w) Finset.univ (m+2))
    (S : Finset (Bracket ι)) (hs : ∀ b ∈ S, (b.tail.sum fun _ d => d) ≤ m)
    (c : Bracket ι → ℝ) (H : J → MvPolynomial ι ℝ)
    (hH : ∀ j, (H j).totalDegree ≤ m+2)
    (h : ∀ a, let u := orders prime (x a) ∘ Sum.inl
              let v := orders prime (x a) ∘ Sum.inr
              (∑ b ∈ S, c b * (u b.i * v b.j - u b.j * v b.i) *
               b.tail.prod (fun i e => u i ^ e)) +
                ∑ j, w a j * eval u (H j) = 0) :
    (∀ b ∈ S, c b = 0) ∧ ∀ j, H j = 0 := by
  apply rank_brackets (exactAt_of_grids prime hp x hx w _ hg) S c H (rows_degree S c m hs) hH
  intro a
  have e := h a
  dsimp only at e
  rw [← rows_value] at e
  exact e
end Wedge

/-- Real independence of the tested columns forces rational generation
when the number of tests bounds the dimension. No injectivity conjecture
for a real period map is required. -/
theorem span_of_tests {V : Type} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
    (z : A → V) (φ : ι → V →ₗ[ℚ] ℝ)
    (hd : finrank ℚ V ≤ Fintype.card ι)
    (hr : ∀ c : ι → ℝ, (∀ a, ∑ i, c i * φ i (z a) = 0) → c = 0) :
    Submodule.span ℚ (Set.range z) = ⊤ := by
  let W := Submodule.span ℚ (Set.range z)
  let b := Module.finBasis ℚ W
  let M : (ι → ℝ) →ₗ[ℝ] (Fin (finrank ℚ W) → ℝ) :=
    { toFun := fun c j => ∑ i, c i * φ i (b j).val
      map_add' := by intro c d; funext j; simp [add_mul,Finset.sum_add_distrib]
      map_smul' := by intro c d; funext j; simp [Finset.mul_sum,mul_assoc] }
  have hi : Function.Injective M := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro c hc
    let L : W →ₗ[ℚ] ℝ := ∑ i, c i • (φ i).comp W.subtype
    have hL : L = 0 := by
      apply b.ext
      intro j
      simpa [L,M,LinearMap.sum_apply] using congrFun hc j
    apply hr
    intro a
    let y : W := ⟨z a,Submodule.subset_span (Set.mem_range_self a)⟩
    have he : L y = 0 := by rw [hL]; rfl
    simpa [L,y,LinearMap.sum_apply] using he
  have hle := LinearMap.finrank_le_finrank_of_injective hi
  rw [Module.finrank_pi,Module.finrank_pi,Fintype.card_fin] at hle
  exact Submodule.eq_top_of_finrank_eq (le_antisymm (Submodule.finrank_le W) (hd.trans hle))

end CommonPrimeCutoff
#print axioms CommonPrimeCutoff.column_test
#print axioms CommonPrimeCutoff.span_of_tests
