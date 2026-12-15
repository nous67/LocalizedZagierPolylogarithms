import SupportLeading

/-!
# Finite differences on smaller balls

The radius loss is bounded by the number of shifts times the largest
step norm.
-/
noncomputable section
open SupportDifference
open scoped Classical
namespace SupportLeading
set_option maxHeartbeats 1500000

variable {E : Type*} [NormedAddCommGroup E] {ρ r : ℝ} {x c : E}

theorem norm_steps (ts : List E) (h : ∀ u ∈ ts, ‖u‖ ≤ ρ) : ‖ts.sum‖ ≤ ts.length * ρ := by
  induction ts with
  | nil => simp
  | cons u ts ih =>
    rw [List.sum_cons,List.length_cons,Nat.cast_add,Nat.cast_one,add_mul,one_mul,add_comm _ ρ]
    exact (norm_add_le _ _).trans (add_le_add (h u (by simp))
      (ih fun v hv => h v (List.mem_cons_of_mem _ hv)))

theorem translate_mem_ball {n : ℕ} (hρ : 0 ≤ ρ) (hx : dist x c + n * ρ < r)
    (ts : List E) (ht : ts.length ≤ n) (hs : ∀ u ∈ ts, ‖u‖ ≤ ρ) :
    x + ts.sum ∈ Metric.ball c r := by
  have hn : ‖ts.sum‖ ≤ n * ρ :=
    (norm_steps ts hs).trans (mul_le_mul_of_nonneg_right (by exact_mod_cast ht) hρ)
  rw [Metric.mem_ball,add_comm]
  refine lt_of_le_of_lt (dist_triangle _ x c) ?_
  rw [dist_add_self_left,add_comm]
  exact lt_of_le_of_lt (add_le_add_left hn _) hx

theorem transfer_ball (P : E → Prop) (xs ys : List E)
    (hpair : List.Forall₂ (fun x y => P (x-y)) xs ys)
    (d : ℕ) (f : E → ℝ) (hf : Degree P (d+1) f)
    (hρ : 0 ≤ ρ) (hs : ∀ u ∈ xs ++ ys, ‖u‖ ≤ ρ)
    (hz : ∀ z ∈ Metric.ball c r, product ys f z = 0)
    (hx : dist x c + ↑(d*xs.length) * ρ < r) :
    (product xs ^ (d+1)) f x = 0 := by
  apply transfer P xs ys hpair d f hf x
  intro ts ht hm
  exact hz _ (translate_mem_ball hρ hx ts ht fun u hu => hs u (List.mem_append.mpr (hm u hu)))

end SupportLeading
#print axioms SupportLeading.translate_mem_ball
#print axioms SupportLeading.transfer_ball

