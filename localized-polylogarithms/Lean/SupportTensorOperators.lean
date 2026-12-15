import SupportTensor

/-!
# The tensor projections commute and are idempotent

The elimination remainder is independent of the enumeration of the
support. These identities are global on unrestricted functions.
-/
noncomputable section
open Finset SliceDifferentiation
open scoped Classical
namespace SupportTensor
set_option maxHeartbeats 1300000

variable {I J : Type} [DecidableEq I] [DecidableEq J]
    {M : ℕ} (v : Fin (M+1) → ℝ) (i k : I) (j b : J)

theorem replace_other (h : (i,j) ≠ (k,b)) (x : Space I J) (t : ℝ) :
    replace i j x t k b = x k b := by
  by_cases he : i = k
  · subst k
    have hj : b ≠ j := by rintro rfl; contradiction
    simp [replace,hj]
  · simp [replace,Ne.symm he]

theorem replace_swap (h : (i,j) ≠ (k,b)) (x : Space I J) (s t : ℝ) :
    replace k b (replace i j x s) t = replace i j (replace k b x t) s := by
  by_cases he : i = k
  · subst k
    have hj : j ≠ b := by rintro rfl; contradiction
    simp only [replace,Function.update_self,Function.update_idem]
    rw [Function.update_comm hj]
  · simp only [replace,Function.update_of_ne he,Function.update_of_ne (Ne.symm he)]
    exact Function.update_comm he _ _ _

theorem scalar_commute : Commute (scalar v i j) (scalar v k b) := by
  by_cases h : (i,j) = (k,b)
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
    exact Commute.refl _
  show scalar v i j * scalar v k b = scalar v k b * scalar v i j
  ext f x
  simp only [Module.End.mul_apply,scalar_eval,replace_other i k j b h,replace_other k i b j (Ne.symm h),
    replace_swap i k j b h,sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_right_comm _ _ _

theorem scalar_at (hv : Function.Injective v) (f : Space I J → ℝ)
    (x : Space I J) (a : Fin (M+1)) :
    scalar v i j f (replace i j x (v a)) = f (replace i j x (v a)) := by
  let y := replace i j x (v a)
  have he : y i j = v a := by simp [y,replace]
  change (Lagrange.interpolate univ v (fun c => f (replace i j y (v c)))).eval (y i j) = f y
  rw [he,Lagrange.eval_interpolate_at_node _ hv.injOn (mem_univ a),← he,replace_self]

theorem scalar_idem (hv : Function.Injective v) : (scalar v i j)^2 = scalar v i j := by
  rw [pow_two]
  ext f x
  rw [Module.End.mul_apply,scalar_eval,scalar_eval]
  simp only [scalar_at v i j hv]

variable [Fintype J]

theorem tensor_commute : Commute (tensor (J:=J) v i) (tensor (J:=J) v k) :=
  commute_product _ _ fun b => (commute_product _ _ fun j => scalar_commute v k i b j).symm

theorem tensor_idem (hv : Function.Injective v) : (tensor (J:=J) v i)^2 = tensor (J:=J) v i := by
  unfold tensor
  rw [product_power _ _ (fun j b => scalar_commute v i i j b)]
  simp only [scalar_idem v i _ hv]

theorem remainder_perm {l t : List I} (h : l.Perm t) (f : Space I J → ℝ) :
    remainder v l f = remainder v t f := by
  induction h generalizing f with
  | nil => rfl
  | cons a _ ih => exact ih _
  | swap a b l =>
    have he : tensor v a (tensor v b f) = tensor v b (tensor v a f) :=
      DFunLike.congr_fun (tensor_commute (J:=J) v a b).eq f
    simp only [remainder,map_sub,he]
    congr 1
    abel
  | trans _ _ ih ih' => exact (ih f).trans (ih' f)

end SupportTensor
#print axioms SupportTensor.tensor_commute
#print axioms SupportTensor.tensor_idem
#print axioms SupportTensor.remainder_perm
