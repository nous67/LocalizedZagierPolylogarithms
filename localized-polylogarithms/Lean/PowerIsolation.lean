import Mathlib

/-!
# Power interpolation with varying auxiliary offsets

The argument is algebraic over any field of characteristic zero. To recover the
two inputs of Section 3, use V = V₀ × V₀, with x = (q,p) and b = (v,u).
The target and the source may be infinite dimensional. Each homogeneous
piece is represented by the diagonal of a multilinear map; symmetry is
unnecessary. Testing by a functional annihilating S avoids coordinates on W/S.
-/

noncomputable section
open Polynomial Finset

namespace PowerIsolation
variable {K V W : Type*} [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W]

abbrev Piece (K V W : Type*) [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] (n : ℕ) :=
  MultilinearMap K (fun _ : Fin n => V) W

def diagonal {n : ℕ} (F : Piece K V W n) (x : V) : W :=
  F (fun _ => x)

/-- Test the translated degree-n term against an arbitrary linear functional. -/
def test {n : ℕ} (F : Piece K V W n) (φ : W →ₗ[K] K) (b x : V) : K[X] :=
  ∑ s : Finset (Fin n), monomial s.card
    (φ (F (s.piecewise (fun _ => x) (fun _ => b))))

theorem test_eval {n : ℕ} (F : Piece K V W n) (φ : W →ₗ[K] K) (b x : V) (t : K) :
    (test F φ b x).eval t = φ (diagonal F (b + t • x)) := by
  rw [test, Polynomial.eval_finset_sum, diagonal, add_comm b]
  change _ = φ (F ((fun _ : Fin n => t • x) + (fun _ => b)))
  rw [F.map_add_univ, map_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  let z := s.piecewise (fun _ => x) (fun _ => b)
  have h : s.piecewise (fun _ => t • x) (fun _ => b) =
      s.piecewise (fun i => t • z i) z := by
    ext i
    by_cases hi : i ∈ s <;> simp [z, hi]
  rw [h, F.map_piecewise_smul (fun _ => t), map_smul, prod_const,
    smul_eq_mul, Polynomial.eval_monomial, mul_comm]

theorem test_degree {n : ℕ} (F : Piece K V W n) (φ : W →ₗ[K] K) (b x : V) :
    (test F φ b x).natDegree ≤ n := by
  apply natDegree_sum_le_of_forall_le
  intro s _
  exact (natDegree_monomial_le _).trans (by simpa using s.card_le_univ)

/-- At degree n exactly the full subset contributes, so b disappears. -/
theorem test_top {n : ℕ} (F : Piece K V W n) (φ : W →ₗ[K] K) (b x : V) :
    (test F φ b x).coeff n = φ (diagonal F x) := by
  rw [test, finset_sum_coeff, sum_eq_single (univ : Finset (Fin n))]
  · simp [diagonal]
  · intro s _ hs
    have hlt : s.card < n := by
      simpa using Finset.card_lt_card (Finset.ssubset_univ_iff.mpr hs)
    rw [coeff_monomial, if_neg hlt.ne]
  · simp

def partialSum (F : ∀ i, Piece K V W i) (n : ℕ) (y : V) : W :=
  ∑ i ∈ range (n+1), diagonal (F i) y

variable [CharZero K]

/-- N+1 distinct positive powers are enough for *every* n ≤ N.
There is no requirement that the samples include zero. -/
theorem leading_mem (S : Submodule K W) (F : ∀ i, Piece K V W i)
    {n N : ℕ} (hn : n ≤ N) (b x : V)
    (h : ∀ t : ℕ, 1 ≤ t → t ≤ N+1 → partialSum F n (b + (t : K) • x) ∈ S) :
    diagonal (F n) x ∈ S := by
  by_contra hx
  obtain ⟨φ,hφ,hS⟩ := Submodule.exists_le_ker_of_notMem hx
  let p := ∑ i ∈ range (n+1), test (F i) φ b x
  have hd : p.natDegree ≤ n := by
    apply natDegree_sum_le_of_forall_le
    intro i hi
    exact (test_degree _ _ _ _).trans (Nat.le_of_lt_succ (mem_range.mp hi))
  have hp : p = 0 := by
    apply Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero p
      (f := fun a : Fin (N+1) => ((a.val+1 : ℕ) : K))
    · intro i j he
      apply Fin.ext
      exact Nat.add_right_cancel (Nat.cast_injective (R := K) he)
    · intro i
      have h0 : φ (partialSum F n (b + ((i.val+1 : ℕ) : K) • x)) = 0 :=
        hS (h (i.val+1) (Nat.succ_pos _) i.isLt)
      simpa only [p, Polynomial.eval_finset_sum, test_eval, partialSum, map_sum] using h0
    · rw [Fintype.card_fin]
      exact Nat.lt_succ_of_le (hd.trans hn)
  have hc : p.coeff n = φ (diagonal (F n) x) := by
    dsimp only [p]
    rw [finset_sum_coeff, sum_eq_single n]
    · exact test_top _ _ _ _
    · intro i hi hne
      exact coeff_eq_zero_of_natDegree_lt ((test_degree _ _ _ _).trans_lt
        (lt_of_le_of_ne (Nat.le_of_lt_succ (mem_range.mp hi)) hne))
    · simp
  exact hφ (hc.symm.trans (by rw [hp, coeff_zero]))

/-- Remove all higher pieces globally before interpolating a lower one.
The hypothesis `detect` expresses the separate polynomial grid argument
for admissible directions. A single offset is used along each finite
progression, but different directions may have unrelated offsets. -/
theorem all_pieces_mem (S : Submodule K W) (F : ∀ i, Piece K V W i)
    (D : Set V) (N : ℕ)
    (detect : ∀ i ≤ N, (∀ x ∈ D, diagonal (F i) x ∈ S) → ∀ y, diagonal (F i) y ∈ S)
    (samples : ∀ x ∈ D, ∃ b : V, ∀ t : ℕ, 1 ≤ t → t ≤ N+1 →
      partialSum F N (b + (t : K) • x) ∈ S) :
    ∀ i ≤ N, ∀ y, diagonal (F i) y ∈ S := by
  suffices remove : ∀ n ≤ N,
      (∀ x ∈ D, ∃ b : V, ∀ t : ℕ, 1 ≤ t → t ≤ N+1 →
        partialSum F n (b + (t : K) • x) ∈ S) →
      ∀ i ≤ n, ∀ y, diagonal (F i) y ∈ S from
    remove N le_rfl samples
  intro n
  induction n with
  | zero =>
    intro hn h i hi
    have hi0 := Nat.eq_zero_of_le_zero hi
    subst i
    apply detect 0 hn
    intro x hx
    obtain ⟨b,hb⟩ := h x hx
    exact leading_mem S F hn b x hb
  | succ n ih =>
    intro hn h i hi
    have htop : ∀ y, diagonal (F (n+1)) y ∈ S := by
      apply detect _ hn
      intro x hx
      obtain ⟨b,hb⟩ := h x hx
      exact leading_mem S F hn b x hb
    rcases Nat.eq_or_lt_of_le hi with he | hl
    · exact he.symm ▸ htop
    · refine ih (Nat.le_of_succ_le hn) ?_ i (Nat.le_of_lt_succ hl)
      intro x hx
      obtain ⟨b,hb⟩ := h x hx
      refine ⟨b, fun t ht hN => ?_⟩
      have hh := hb t ht hN
      rw [partialSum, sum_range_succ] at hh
      simpa only [partialSum, add_sub_cancel_right] using
        S.sub_mem hh (htop (b + (t : K) • x))

end PowerIsolation

#print axioms PowerIsolation.test_top
#print axioms PowerIsolation.leading_mem
#print axioms PowerIsolation.all_pieces_mem
