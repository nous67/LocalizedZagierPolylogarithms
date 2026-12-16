import CommonFaces
import CommonColumns

/-! A direct proof of column independence from the two families of
padded grids. No homogeneous decomposition is needed. -/
open MvPolynomial ArithmeticLocalization
open scoped Classical
noncomputable section
namespace CommonPrimeCutoff
set_option maxHeartbeats 1400000
variable {ι J A : Type} [Fintype ι] [Fintype J] {n : ℕ}

theorem paired_rank (prime : ι → ℕ) (x : A → ℚ) (w : A → J → ℝ)
    (hg : PairedGrids (data prime x w) n)
    (F : ι → MvPolynomial ι ℝ) (H : J → MvPolynomial ι ℝ)
    (hF : ∀ i, (F i).totalDegree < n) (hH : ∀ j, (H j).totalDegree ≤ n)
    (h : ∀ a, let z := orders prime (x a)
              (∑ i, z (.inr i) * eval (z ∘ Sum.inl) (F i)) +
                ∑ j, w a j * eval (z ∘ Sum.inl) (H j) = 0) :
    (∀ i, F i = 0) ∧ ∀ j, H j = 0 := by
  let P : Option J → Poly ι := fun j => Option.elim j (affine F) (fun k => left (H k))
  have hd : ∀ j, (P j).totalDegree ≤ n := by
    rintro (_|j)
    · exact affine_degree hF
    · exact (totalDegree_rename_le _ _).trans (hH j)
  have hk : (data prime x w).Kills P := by
    intro a
    funext l
    let z := orders prime (x a)
    change eval z (affine F) + ∑ j, w a j * eval z (left (H j)) = 0
    simpa only [affine,map_sum,map_mul,eval_X,left_eval,z] using h a
  constructor
  · intro i
    suffices X i * F i = 0 from (mul_eq_zero.mp this).resolve_left (X_ne_zero i)
    apply poly_faces (n := n)
    · refine (totalDegree_mul ..).trans ?_
      rw [totalDegree_X,add_comm]
      exact hF i
    intro t ht
    by_cases hi : i ∈ t
    · obtain ⟨y,hy,h₁,h₂⟩ := hg t ht
      refine ⟨y ∘ Sum.inl,fun u hu => ?_⟩
      apply subtract_at F u (y ∘ Sum.inr) i
      · apply on_seeds hd hk none
        rw [← first_directions t y hy u hu]
        exact h₁.reach _
      · apply on_seeds hd hk none
        simp only [Function.comp_apply]
        rw [← moved_directions t y hy u hu i hi]
        exact (h₂ i hi).reach _
    · exact ⟨0,fun u hu => by simp [hu i hi]⟩
  · intro j
    apply poly_faces _ (hH j)
    intro t ht
    obtain ⟨y,hy,h₁,_⟩ := hg t ht
    refine ⟨y ∘ Sum.inl,fun u hu => ?_⟩
    have e : eval (Sum.elim u (y ∘ Sum.inr)) (left (H j)) = 0 := by
      apply on_seeds hd hk (some j)
      rw [← first_directions t y hy u hu]
      exact h₁.reach _
    rw [left_eval] at e
    exact e

variable [LinearOrder ι]

theorem paired_columns (prime : ι → ℕ)
    (x : A → ℚ)
    (w : A → J → ℝ) (m : ℕ) (hg : PairedGrids (data prime x w) (m+2))
    (S : Finset (Bracket ι)) (hs : ∀ b ∈ S, (b.tail.sum fun _ d => d) ≤ m)
    (c : Bracket ι → ℝ) (H : J → MvPolynomial ι ℝ)
    (hH : ∀ j, (H j).totalDegree ≤ m+2)
    (h : ∀ a, let u := orders prime (x a) ∘ Sum.inl
              let v := orders prime (x a) ∘ Sum.inr
              (∑ b ∈ S, c b * (u b.i * v b.j - u b.j * v b.i) *
               b.tail.prod (fun i e => u i ^ e)) +
                ∑ j, w a j * eval u (H j) = 0) :
    (∀ b ∈ S, c b = 0) ∧ ∀ j, H j = 0 := by
  obtain ⟨h₁,h₂⟩ := paired_rank prime x w hg (rows S c) H (rows_degree S c m hs) hH
    (fun a => by dsimp only; rw [rows_value]; exact h a)
  exact ⟨recover S c h₁,h₂⟩

/-- Proposition 2.1's real rank calculation given the paired grids
for the actual valuations and the chosen real period rows. -/
theorem full_rank_paired (prime : ι → ℕ)
    (x : A → ℚ)
    (w : A → J → ℝ) (m : ℕ) (hg : PairedGrids (data prime x w) (m+2))
    (S : Finset (Bracket ι)) (hs : ∀ b ∈ S, (b.tail.sum fun _ d => d) ≤ m)
    (T : J → Finset (ι →₀ ℕ)) (ht : ∀ j, ∀ d ∈ T j, (d.sum fun _ e => e) ≤ m+2)
    (c : Column S T → ℝ)
    (h : ∀ a, ∑ i, c i * value S T (orders prime (x a) ∘ Sum.inl)
        (orders prime (x a) ∘ Sum.inr) (w a) i = 0) : c = 0 :=
  full_rank_of_test prime x w m S (paired_columns prime x w m hg S hs) T ht c h

end CommonPrimeCutoff
#print axioms CommonPrimeCutoff.paired_rank
#print axioms CommonPrimeCutoff.full_rank_paired
