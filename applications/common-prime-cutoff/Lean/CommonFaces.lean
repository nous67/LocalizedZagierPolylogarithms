import CommonGrid
import LocalizationFaces

/-! Two families of triples suffice for the column calculation in §3.
Keep the same base point, put all prescribed primes in the first
coefficient, then move one to the denominator. The outside valuations
of the base point need not lie on the cubic locus. -/
open MvPolynomial ArithmeticLocalization
open scoped Classical
noncomputable section
namespace CommonPrimeCutoff
set_option maxHeartbeats 1200000
variable {ι J A : Type} [Fintype ι] {n : ℕ}

def firstOnly (_i : ι) : Branch := .first
def moveOne (i : ι) (j : ι) : Branch := if j = i then .denominator else .first

/-- The exponents and balancing choices may differ between the two
tests. Only the offset y must be common for the prescribed set t. -/
def PairedGrids (D : Samples ι A (Option J) Unit) (n : ℕ) : Prop :=
  ∀ t : Finset ι, t.card ≤ n →
    ∃ y : Point ι, (∀ i ∈ t, y (.inl i) = 0) ∧
      Padded n (seeds D n) y (directions Finset.univ t firstOnly) ∧
      ∀ i ∈ t, Padded n (seeds D n) y (directions Finset.univ t (moveOne i))

theorem first_directions (t : Finset ι) (y : Point ι)
    (hy : ∀ i ∈ t, y (.inl i) = 0) (u : ι → ℝ)
    (hu : ∀ i ∉ t, u i = y (.inl i)) :
    y + directions Finset.univ t firstOnly (Sum.elim u u) =
      Sum.elim u (y ∘ Sum.inr) := by
  funext k
  cases k with
  | inl j | inr j =>
    by_cases h : j ∈ t
    · simp [directions,flatten,coords,firstOnly,along,h,hy j h]
    · simp [directions,flatten,coords,h,hu j h]

theorem moved_directions (t : Finset ι) (y : Point ι)
    (hy : ∀ i ∈ t, y (.inl i) = 0) (u : ι → ℝ)
    (hu : ∀ i ∉ t, u i = y (.inl i)) (i : ι) (hi : i ∈ t) :
    y + directions Finset.univ t (moveOne i) (Sum.elim (fun j => if j = i then -u j else u j) u) =
      Sum.elim u (fun j => y (.inr j) + if j = i then u j else 0) := by
  funext k
  cases k with
  | inl j | inr j =>
    by_cases e : j = i
    · subst j; simp [directions,flatten,coords,moveOne,along,hi,hy i hi]
    by_cases h : j ∈ t
    · simp [directions,flatten,coords,moveOne,along,h,hy j h,e]
    · simp [directions,flatten,coords,h,hu j h,e]

omit [Fintype ι] in
theorem on_seeds {D : Samples ι A (Option J) Unit} {P : Option J → Poly ι}
    (hP : ∀ j, (P j).totalDegree ≤ n) (h : D.Kills P) (j : Option J)
    (z : Point ι) (hz : Reach n (seeds D n) z) : eval z (P j) = 0 := by
  apply hz.zero _ (hP j)
  rintro _ ⟨G,m,rfl⟩
  apply G.restrict (fun l u => eval (G.weight u) (P l))
    (fun l => low_substitution _ (hP l) _ G.additive) _ j m
  intro e
  simp only [G.agree]
  exact h (G.sample e)

theorem poly_faces (p : MvPolynomial ι ℝ) (hp : p.totalDegree ≤ n)
    (h : ∀ t : Finset ι, t.card ≤ n →
      ∃ y : ι → ℝ, ∀ x : ι → ℝ, (∀ i ∉ t, x i = y i) → eval x p = 0) : p = 0 := by
  have hl : Low n (fun x : ι → ℝ => eval x p) := low_substitution p hp id
    (fun j => Low.localTerm {j} (by simp) _ (fun _ _ e => e j (by simp)))
  apply MvPolynomial.funext
  intro x
  rw [map_zero]
  apply face_recovery (D := fun _ _ => True) hl _ x (fun _ => trivial)
  intro t ht
  obtain ⟨y,hy⟩ := h t ht
  exact ⟨y,fun _ => trivial,fun u _ => hy u⟩

theorem subtract_at (F : ι → MvPolynomial ι ℝ) (u v : ι → ℝ) (i : ι)
    (h : eval (Sum.elim u v) (affine F) = 0)
    (h' : eval (Sum.elim u (fun j => v j + if j = i then u j else 0)) (affine F) = 0) :
    eval u (X i * F i) = 0 := by
  simp only [affine,map_sum,map_mul,eval_X,left_eval,Function.comp_def,Sum.elim_inl,Sum.elim_inr,
    add_mul,Finset.sum_add_distrib] at h h'
  rw [h,zero_add,Finset.sum_eq_single i] at h'
  · simpa using h'
  · intro j _ hj; simp [hj]
  · simp

end CommonPrimeCutoff
#print axioms CommonPrimeCutoff.moved_directions
#print axioms CommonPrimeCutoff.poly_faces
#print axioms CommonPrimeCutoff.subtract_at
