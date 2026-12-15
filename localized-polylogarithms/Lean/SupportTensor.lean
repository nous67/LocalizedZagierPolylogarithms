import SupportDifference

/-!
# Scalar Lagrange projections and tensor interpolation on one label

The space of unrestricted functions lets us apply differences algebraically.
Statements on open cubes will only use values in those cubes.
-/
noncomputable section
open Finset Filter Metric SupportDifference
open scoped Classical Topology
namespace SupportTensor
set_option maxHeartbeats 1600000

abbrev Space (I J : Type) := I → J → ℝ

variable {I J : Type} [DecidableEq I] [DecidableEq J]
    {M : ℕ} (v : Fin (M+1) → ℝ) (i : I) (j : J)

def replace (x : Space I J) (t : ℝ) : Space I J :=
  Function.update x i (Function.update (x i) j t)

theorem replace_self (x : Space I J) : replace i j x (x i j) = x := by
  simp [replace]

theorem replace_cont : Continuous (fun p : Space I J × ℝ => replace i j p.1 p.2) := by
  apply continuous_pi
  intro l
  apply continuous_pi
  intro a
  by_cases hl : l = i
  · subst l
    by_cases ha : a = j
    · subst a; simp only [replace,Function.update_self]; exact continuous_snd
    · simp only [replace,Function.update_self,Function.update_of_ne ha]; fun_prop
  · simp only [replace,Function.update_of_ne hl]; fun_prop

def scalar : Module.End ℝ (Space I J → ℝ) where
  toFun f x := (Lagrange.interpolate univ v (fun a => f (replace i j x (v a)))).eval (x i j)
  map_add' f g := by
    funext x
    simp only [Pi.add_apply,Lagrange.interpolate_apply,Polynomial.eval_finset_sum,
      Polynomial.eval_mul,Polynomial.eval_C,add_mul,sum_add_distrib]
  map_smul' c f := by
    funext x
    simp only [RingHom.id_apply,Pi.smul_apply,smul_eq_mul,Lagrange.interpolate_apply,
      Polynomial.eval_finset_sum,Polynomial.eval_mul,Polynomial.eval_C,mul_assoc,mul_sum]

theorem scalar_eval (f : Space I J → ℝ) (x : Space I J) :
    scalar v i j f x =
      ∑ a, f (replace i j x (v a)) * (Lagrange.basis univ v a).eval (x i j) := by
  change (Lagrange.interpolate _ _ _).eval _ = _
  simp only [Lagrange.interpolate_apply,Polynomial.eval_finset_sum,Polynomial.eval_mul,Polynomial.eval_C]

theorem replace_shift (x w : Space I J) (hw : w i = 0) (t : ℝ) :
    replace i j (x+w) t = replace i j x t + w := by
  funext l
  by_cases hl : l = i
  · subst l; simp [replace,hw]
  · simp [replace,hl]

theorem scalar_shift (w : Space I J) (hw : w i = 0) :
    Commute (shift w) (scalar v i j) := by
  show shift w * scalar v i j = scalar v i j * shift w
  ext f x
  simp only [Module.End.mul_apply,shift_apply,scalar_eval,replace_shift i j x w hw,Pi.add_apply,hw,
    Pi.zero_apply,add_zero]

theorem replace_add (x : Space I J) (s h : ℝ) :
    replace i j x s + Pi.single i (Pi.single j h) = replace i j x (s+h) := by
  funext l a
  by_cases hl : l = i
  · subst l
    by_cases ha : a = j <;> simp [replace,ha]
  · simp [replace,hl]

theorem fwd_replace (f : Space I J → ℝ) (x : Space I J) (n : ℕ) (h t : ℝ) :
    (fwdDiff h)^[n] (fun s => f (replace i j x s)) t =
      (delta (Pi.single i (Pi.single j h)) ^ n) f (replace i j x t) := by
  induction n generalizing t with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply',fwdDiff,pow_succ',Module.End.mul_apply,delta_apply,
      replace_add,ih,ih]

variable [Fintype J]

def tensor : Module.End ℝ (Space I J → ℝ) :=
  ((univ : Finset J).toList.map (scalar v i)).prod

theorem tensor_shift (w : Space I J) (hw : w i = 0) :
    Commute (shift w) (tensor v i) :=
  SliceDifferentiation.commute_product _ _ (fun j => scalar_shift v i j w hw)

theorem tensor_product (l : List (Space I J)) (h : ∀ w ∈ l, w i = 0) :
    Commute (product l) (tensor v i) := by
  induction l with
  | nil => exact Commute.one_left _
  | cons w l ih =>
    rw [product_cons]
    exact ((tensor_shift v i w (h w List.mem_cons_self)).sub_left
      (Commute.one_left _)).mul_left (ih fun u hu => h u (List.mem_cons_of_mem w hu))

/-- Apply the complement of each chosen label projection in list order. -/
def remainder : List I → (Space I J → ℝ) → (Space I J → ℝ)
  | [], f => f
  | i :: l, f => remainder l (f - tensor v i f)

variable [Fintype I] {r : ℝ}

omit [DecidableEq I] [DecidableEq J] in
theorem cube (hr : 0 < r) (x : Space I J) :
    x ∈ ball 0 r ↔ ∀ l a, x l a ∈ Set.Ioo (-r) r := by
  simp only [mem_ball_zero_iff,pi_norm_lt_iff hr,Real.norm_eq_abs,abs_lt,Set.mem_Ioo]

theorem replace_mem (hr : 0 < r) {x : Space I J} (hx : x ∈ ball 0 r)
    {t : ℝ} (ht : t ∈ Set.Ioo (-r) r) : replace i j x t ∈ ball 0 r := by
  rw [cube hr] at hx ⊢
  intro l a
  by_cases hl : l = i
  · subst l
    by_cases ha : a = j
    · subst a; simpa [replace] using ht
    · simpa [replace,ha] using hx i a
  · simpa [replace,hl] using hx l a

theorem tensor_eq (hr : 0 < r) (hv : ∀ a, v a ∈ Set.Ioo (-r) r) (f : Space I J → ℝ)
    (he : ∀ j, ∀ x ∈ ball 0 r, f x = scalar v i j f x) :
    ∀ x ∈ ball 0 r, f x = tensor v i f x := by
  unfold tensor
  induction (univ : Finset J).toList with
  | nil => exact fun _ _ => rfl
  | cons j l ih =>
    intro x hx
    rw [List.map_cons,List.prod_cons,Module.End.mul_apply]
    refine (he j x hx).trans ?_
    rw [scalar_eval,scalar_eval]
    exact sum_congr rfl fun a _ => congrArg (· * _) (ih _ (replace_mem i j hr hx (hv a)))

theorem tensor_cont (hr : 0 < r) (hv : ∀ a, v a ∈ Set.Ioo (-r) r) {f : Space I J → ℝ}
    (hf : ContinuousOn f (ball 0 r)) : ContinuousOn (tensor v i f) (ball 0 r) := by
  unfold tensor
  induction (univ : Finset J).toList with
  | nil => exact hf
  | cons j l ih =>
    simp only [List.map_cons,List.prod_cons,Module.End.mul_apply,show
      ∀ f : Space I J → ℝ, scalar v i j f = fun x =>
        ∑ a, f (replace i j x (v a)) * (Lagrange.basis univ v a).eval (x i j)
      from fun f => funext (scalar_eval v i j f)]
    apply continuousOn_finset_sum
    intro a _
    exact (ih.comp ((replace_cont i j).comp
      (continuous_id.prodMk continuous_const)).continuousOn
      (fun _ hx => replace_mem i j hr hx (hv a))).mul
      (((Lagrange.basis univ v a).continuous.comp
        ((continuous_apply j).comp (continuous_apply i))).continuousOn)

end SupportTensor
#print axioms SupportTensor.tensor_product
#print axioms SupportTensor.tensor_cont
#print axioms SupportTensor.fwd_replace
