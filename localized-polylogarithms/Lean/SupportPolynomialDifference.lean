import SupportPolynomial
import SupportDifference

/-!
# Polynomial values under a list of finite differences

The input is an arbitrary additive group. Each coordinate is an additive
map with a possible constant offset. A factor may depend on other labels
as long as each selected shift fixes it. No regularity assumptions on
the factor or on the coordinate map are needed.
-/
noncomputable section
open MvPolynomial SupportDifference
namespace SupportPolynomial
set_option maxHeartbeats 1200000

variable {σ E : Type*} [AddCommGroup E]
    (φ : E →+ (σ → ℝ)) (a : σ → ℝ) (P : MvPolynomial σ ℝ) (vs : List E)

theorem product_eval_with_factor (g : E → ℝ) (hg : ∀ v ∈ vs, ∀ x, g (x+v) = g x) :
    product vs (fun x => g x * eval (a + φ x) P) =
      fun x => g x * eval (a + φ x) (iterated (vs.map φ) P) := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    rw [product_cons,Module.End.mul_apply,ih (fun w hw => hg w (List.mem_cons_of_mem _ hw))]
    funext x
    change g (x+v) * eval (a + φ (x+v)) (iterated (vs.map φ) P) -
      g x * eval (a + φ x) (iterated (vs.map φ) P) =
      g x * eval (a + φ x) (step (φ v) (iterated (vs.map φ) P))
    rw [hg _ (List.mem_cons_self ..),map_add,← add_assoc,eval_step,mul_sub]

theorem product_eval :
    product vs (fun x => eval (a + φ x) P) =
      fun x => eval (a + φ x) (iterated (vs.map φ) P) := by
  simpa only [one_mul] using product_eval_with_factor φ a P vs (fun _ => 1) (by intros; rfl)

theorem kill_with_factor (h : P.totalDegree < vs.length)
    (g : E → ℝ) (hg : ∀ v ∈ vs, ∀ x, g (x+v) = g x) :
    product vs (fun x => g x * eval (a + φ x) P) = 0 := by
  rw [product_eval_with_factor φ a P vs g hg,iterated_zero _ _ (by simpa using h)]
  funext x
  simp

theorem kill_affine (h : P.totalDegree < vs.length) :
    product vs (fun x => eval (a + φ x) P) = 0 := by
  rw [product_eval φ a P vs,iterated_zero _ _ (by simpa using h)]
  funext x
  simp

theorem kill (h : P.totalDegree < vs.length) :
    product vs (fun x => eval (φ x) P) = 0 := by
  simpa only [zero_add] using kill_affine φ 0 P vs h

theorem kill_power_with_factor {D : ℕ} (h : P.totalDegree ≤ D) (v : E)
    (g : E → ℝ) (hg : ∀ x, g (x+v) = g x) :
    (delta v ^ (D+1)) (fun x => g x * eval (a + φ x) P) = 0 := by
  rw [← product_replicate]
  refine kill_with_factor φ a P _ (by simpa using Nat.lt_succ_of_le h) g ?_
  intro w hw
  rw [(List.mem_replicate.mp hw).2]
  exact hg

end SupportPolynomial
#print axioms SupportPolynomial.product_eval_with_factor
#print axioms SupportPolynomial.kill_with_factor
#print axioms SupportPolynomial.kill_affine
#print axioms SupportPolynomial.kill
#print axioms SupportPolynomial.kill_power_with_factor
