import GoncharovLeading

/-!
# Interpolation on a finite product of real grids

Each direction may have its own list of distinct nodes. Vandermonde
weights extend evaluations into a submodule from each grid to the full
affine line. Successive applications give all affine combinations, with
no independence assumption on the directions or dimension bound.
-/
noncomputable section
open Finset
open scoped Classical
namespace GoncharovLeading
set_option maxHeartbeats 1800000

variable {N d : ℕ} {V E I : Type*} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup E] [Module ℝ E] (W : Submodule ℝ V)
    (H : MultilinearMap ℝ (fun _ : Fin d => E) V) (hd : d ≤ N)

def evaluationWeights (t : Fin (N+1) → ℝ) (a : ℝ) (k : Fin (N+1)) : ℝ :=
  ∑ i : Fin (N+1), a^i.val * weights t i k

theorem evaluation_moment (t : Fin (N+1) → ℝ) (ht : Function.Injective t)
    (a : ℝ) (m : ℕ) (hm : m ≤ N) :
    ∑ k, evaluationWeights t a k * (t k)^m = a^m := by
  simp only [evaluationWeights,sum_mul,mul_assoc]
  rw [sum_comm]
  simp only [← mul_sum,fun i => moment t ht i m hm]
  let j : Fin (N+1) := ⟨m,Nat.lt_succ_of_le hm⟩
  rw [sum_eq_single_of_mem j (mem_univ _)]
  · simp [j]
  · intro i _ hne
    have hmi : m ≠ i.val := fun h => hne (Fin.ext h.symm)
    rw [if_neg hmi,mul_zero]

include hd

theorem line_grid (u x : E) (t : Fin (N+1) → ℝ) (ht : Function.Injective t)
    (h : ∀ k, H (fun _ => u + t k • x) ∈ W) (a : ℝ) :
    H (fun _ => u + a • x) ∈ W := by
  have he : (∑ k, evaluationWeights t a k • H (fun _ => u + t k • x)) =
      H (fun _ => u + a • x) := by
    simp only [expand H,smul_sum,smul_smul]
    rw [sum_comm]
    refine sum_congr rfl fun S _ => ?_
    have hs : S.card ≤ d := by simpa using S.card_le_univ
    rw [← sum_smul,evaluation_moment t ht a S.card (hs.trans hd)]
  rw [← he]
  exact W.sum_mem fun k _ => W.smul_mem _ (h k)

theorem product_grid_finset (s : Finset I) (u : E) (v : I → E)
    (t : I → Fin (N+1) → ℝ) (ht : ∀ i, Function.Injective (t i))
    (h : ∀ k : I → Fin (N+1), H (fun _ => u + ∑ i ∈ s, t i (k i) • v i) ∈ W)
    (a : I → ℝ) : H (fun _ => u + ∑ i ∈ s, a i • v i) ∈ W := by
  induction s using Finset.induction_on generalizing u with
  | empty => simpa using h (fun _ => 0)
  | @insert i s hi ih =>
    have eq (c : ℝ) (b : E) : u + (c • v i + b) = u + b + c • v i := by abel
    simp only [sum_insert hi,eq]
    apply line_grid W H hd _ (v i) (t i) (ht i) _ (a i)
    intro j
    have hj : ∀ k : I → Fin (N+1),
        H (fun _ => (u + t i j • v i) + ∑ l ∈ s, t l (k l) • v l) ∈ W := by
      intro k
      have he : ∑ l ∈ s, t l (Function.update k i j l) • v l =
          ∑ l ∈ s, t l (k l) • v l := by
        refine sum_congr rfl fun l hl => ?_
        rw [Function.update_of_ne (show l ≠ i from fun e => hi (e ▸ hl))]
      simpa only [sum_insert hi,Function.update_self,he,add_assoc] using h (Function.update k i j)
    simpa only [add_right_comm u (t i j • v i)] using ih (u + t i j • v i) hj

theorem product_grid [Fintype I] (u : E) (v : I → E)
    (t : I → Fin (N+1) → ℝ) (ht : ∀ i, Function.Injective (t i))
    (h : ∀ k : I → Fin (N+1), H (fun _ => u + ∑ i, t i (k i) • v i) ∈ W)
    (a : I → ℝ) : H (fun _ => u + ∑ i, a i • v i) ∈ W :=
  product_grid_finset W H hd univ u v t ht h a

end GoncharovLeading
#print axioms GoncharovLeading.evaluation_moment
#print axioms GoncharovLeading.line_grid
#print axioms GoncharovLeading.product_grid_finset
#print axioms GoncharovLeading.product_grid
