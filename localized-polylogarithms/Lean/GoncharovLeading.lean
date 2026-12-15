import Mathlib

/-!
# Extracting homogeneous parts from a finite list of shifted evaluations

The interpolation weights are rows of the inverse Vandermonde matrix.
They work for arbitrary real vector spaces, even without a chosen basis.
A multilinear diagonal of degree i contributes its value on the direction
to coefficient i on any affine line. This extracts the highest remaining
degree after the higher diagonals have been removed globally.
-/
noncomputable section
open Finset
open scoped Classical
namespace GoncharovLeading
set_option maxHeartbeats 1800000

variable {N : ℕ} {V E : Type*} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup E] [Module ℝ E] (W : Submodule ℝ V)

def node (k : Fin (N+1)) : ℝ := (k.val : ℝ) + 1

theorem node_injective : Function.Injective (node (N:=N)) := by
  intro i j h
  exact Fin.ext (Nat.cast_injective (R:=ℝ) (add_right_cancel h))

def weights (t : Fin (N+1) → ℝ) (i : Fin (N+1)) : Fin (N+1) → ℝ :=
  (Matrix.vandermonde t)⁻¹ i

theorem moment (t : Fin (N+1) → ℝ) (ht : Function.Injective t)
    (i : Fin (N+1)) (m : ℕ) (hm : m ≤ N) :
    ∑ k, weights t i k * (t k)^m = if m = i.val then 1 else 0 := by
  let j : Fin (N+1) := ⟨m,Nat.lt_succ_of_le hm⟩
  have h := Matrix.nonsing_inv_mul (Matrix.vandermonde t)
    (isUnit_iff_ne_zero.mpr (Matrix.det_vandermonde_ne_zero_iff.mpr ht))
  change ((Matrix.vandermonde t)⁻¹ * Matrix.vandermonde t) i j = _
  simp [h,Matrix.one_apply,Fin.ext_iff,j,eq_comm]

theorem extract (t : Fin (N+1) → ℝ) (ht : Function.Injective t)
    (v : Fin (N+1) → V) (i : Fin (N+1)) :
    ∑ k, weights t i k • (∑ j, (t k)^j.val • v j) = v i := by
  simp only [Finset.smul_sum,smul_smul]
  rw [sum_comm]
  simp only [← Finset.sum_smul,fun j : Fin (N+1) => moment t ht i j.val (Nat.le_of_lt_succ j.isLt)]
  simp [← Fin.ext_iff,ite_smul]

theorem coefficients_at (t : Fin (N+1) → ℝ) (ht : Function.Injective t)
    (v : Fin (N+1) → V) (h : ∀ k, (∑ j, (t k)^j.val • v j) ∈ W) (i : Fin (N+1)) :
    v i ∈ W := by
  rw [← extract t ht v i]
  exact W.sum_mem (fun k _ => W.smul_mem _ (h k))

theorem coefficients (v : Fin (N+1) → V)
    (h : ∀ k : Fin (N+1), (∑ j, ((k.val:ℝ)+1)^j.val • v j) ∈ W) (i : Fin (N+1)) :
    v i ∈ W :=
  coefficients_at W node node_injective v h i

theorem expand {d : ℕ} (H : MultilinearMap ℝ (fun _ : Fin d => E) V)
    (u x : E) (t : ℝ) :
    H (fun _ => u + t • x) =
      ∑ S : Finset (Fin d), t^S.card • H (S.piecewise (fun _ => x) (fun _ => u)) := by
  have eq : (fun _ : Fin d => u + t • x) = (fun _ => t • x) + (fun _ => u) := by
    ext; exact add_comm _ _
  rw [eq,H.map_add_univ]
  refine sum_congr rfl fun S _ => ?_
  let y := S.piecewise (fun _ => x) (fun _ => u)
  have he : S.piecewise (fun _ => t • x) (fun _ => u) =
      S.piecewise (fun j => t • y j) y := by
    funext j
    by_cases hj : j ∈ S <;> simp [y,hj]
  rw [he,H.map_piecewise_smul,prod_const]

theorem diagonal {d : ℕ} (t : Fin (N+1) → ℝ) (ht : Function.Injective t)
    (i : Fin (N+1)) (hd : d ≤ i.val) (H : MultilinearMap ℝ (fun _ : Fin d => E) V)
    (u x : E) :
    ∑ k, weights t i k • H (fun _ => u + t k • x) =
      if d = i.val then H (fun _ => x) else 0 := by
  simp only [expand H,Finset.smul_sum,smul_smul]
  rw [sum_comm]
  have hS (S : Finset (Fin d)) : S.card ≤ d := by simpa using S.card_le_univ
  have hi : i.val ≤ N := Nat.le_of_lt_succ i.isLt
  simp only [← Finset.sum_smul,fun S : Finset (Fin d) =>
    moment t ht i S.card ((hS S).trans (hd.trans hi))]
  rw [sum_eq_single_of_mem univ (mem_univ _)]
  · simp [ite_smul]
  · intro S _ hne
    have hl : S.card < (univ : Finset (Fin d)).card :=
      card_lt_card (ssubset_of_subset_of_ne (subset_univ S) hne)
    rw [card_univ,Fintype.card_fin] at hl
    rw [if_neg (hl.trans_le hd).ne,zero_smul]

variable (H : ∀ i : Fin (N+1), MultilinearMap ℝ (fun _ : Fin i.val => E) V)

/-- Extract one degree. Higher terms have already been handled everywhere,
so their evaluations along the entire shifted line lie in the submodule. -/
theorem leading (i : Fin (N+1)) (u x : E)
    (hsample : ∀ k : Fin (N+1), (∑ j, H j (fun _ => u + ((k.val:ℝ)+1) • x)) ∈ W)
    (hhigher : ∀ j, i < j → ∀ y, H j (fun _ => y) ∈ W) :
    H i (fun _ => x) ∈ W := by
  let a := fun j : Fin (N+1) =>
    ∑ k, weights node i k • H j (fun _ => u + node k • x)
  have hall : ∑ j, a j ∈ W := by
    unfold a
    rw [sum_comm]
    simp only [← Finset.smul_sum]
    exact W.sum_mem fun k _ => W.smul_mem _ (hsample k)
  have hlo (j : Fin (N+1)) (hj : j ≤ i) :
      a j = if j.val = i.val then H j (fun _ => x) else 0 :=
    diagonal node node_injective i hj (H j) u x
  have hrest : ∑ j ∈ univ.erase i, a j ∈ W := by
    refine W.sum_mem fun j hj => ?_
    rcases lt_or_gt_of_ne (mem_erase.mp hj).1 with h|h
    · rw [hlo j h.le,if_neg (show j.val ≠ i.val from (Fin.lt_def.mp h).ne)]
      exact W.zero_mem
    · exact W.sum_mem fun k _ => W.smul_mem _ (hhigher j h _)
  rw [← sum_erase_add _ a (mem_univ i),hlo i le_rfl,if_pos rfl] at hall
  exact (W.add_mem_iff_right hrest).mp hall

/-- A separate offset may be used at each direction of the test set S.
The hypothesis on S is required only for each homogeneous part separately. -/
theorem descend (S : Set E)
    (hsample : ∀ x ∈ S, ∃ u : E, ∀ k : Fin (N+1),
      (∑ i, H i (fun _ => u + ((k.val:ℝ)+1) • x)) ∈ W)
    (hdense : ∀ i, (∀ x ∈ S, H i (fun _ => x) ∈ W) → ∀ x, H i (fun _ => x) ∈ W) :
    ∀ i x, H i (fun _ => x) ∈ W := by
  classical
  let bad := univ.filter fun i => ¬ ∀ x, H i (fun _ => x) ∈ W
  intro j
  by_contra hj
  obtain ⟨i,hi,hmax⟩ := bad.exists_max_image Fin.val ⟨j,mem_filter.mpr ⟨mem_univ _,hj⟩⟩
  apply (mem_filter.mp hi).2
  apply hdense i
  intro x hx
  obtain ⟨u,hu⟩ := hsample x hx
  refine leading W H i u x hu ?_
  intro k hk
  by_contra hb
  exact (Fin.lt_def.mp hk).not_ge (hmax k (mem_filter.mpr ⟨mem_univ _,hb⟩))

end GoncharovLeading
#print axioms GoncharovLeading.coefficients_at
#print axioms GoncharovLeading.coefficients
#print axioms GoncharovLeading.diagonal
#print axioms GoncharovLeading.leading
#print axioms GoncharovLeading.descend
