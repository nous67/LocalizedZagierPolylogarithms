import SupportTensor

/-!
# Explicit sums of continuous coefficients times polynomials

Only the coefficient of a generator is subject to the support
restriction. Its polynomial can involve every real coordinate.
-/
noncomputable section
open Finset Metric MvPolynomial
open scoped Classical
namespace SupportTensor
set_option maxHeartbeats 1600000

variable {I J : Type} [Fintype I] [Fintype J]

inductive Piece (T : Finset I) (r : ℝ) : (Space I J → ℝ) → Prop
  | basic (g : Space I J → ℝ) (hg : ContinuousOn g (ball 0 r))
      (hd : ∀ x y, (∀ i ∈ T, x i = y i) → g x = g y) (P : MvPolynomial (I × J) ℝ) :
      Piece T r (fun x => g x * eval (Function.uncurry x) P)
  | add {f g : Space I J → ℝ} (hf : Piece T r f) (hg : Piece T r g) : Piece T r (f + g)

variable {T U : Finset I} {r : ℝ} {f g : Space I J → ℝ}

theorem Piece.zero : Piece T r (0 : Space I J → ℝ) := by
  simpa using Piece.basic (J:=J) (T:=T) (r:=r) (fun _ => 0) continuousOn_const
    (fun _ _ _ => rfl) 1

theorem Piece.coefficient (hf : ContinuousOn f (ball 0 r))
    (hd : ∀ x y, (∀ i ∈ T, x i = y i) → f x = f y) : Piece T r f := by
  simpa using Piece.basic f hf hd 1

theorem Piece.mono (hf : Piece T r f) (h : T ⊆ U) : Piece U r f := by
  induction hf with
  | basic g hg hd P =>
    exact Piece.basic g hg
      (fun x y he => hd x y (fun i hi => he i (h hi))) P
  | add _ _ a b => exact a.add b

theorem Piece.smul (hf : Piece T r f) (c : ℝ) : Piece T r (c • f) := by
  induction hf with
  | basic g hg hd P =>
    have H := Piece.basic (T:=T) (fun x => c * g x) (continuousOn_const.mul hg)
      (fun x y he => congrArg (c * ·) (hd x y he)) P
    simpa only [mul_assoc,Pi.smul_def,smul_eq_mul] using H
  | add _ _ a b => rw [smul_add]; exact a.add b

theorem Piece.neg (hf : Piece T r f) : Piece T r (-f) := by
  simpa only [neg_one_smul] using hf.smul (-1)

theorem Piece.sub (hf : Piece T r f) (hg : Piece T r g) : Piece T r (f-g) := by
  rw [sub_eq_add_neg]
  exact hf.add hg.neg

theorem Piece.sum {A : Type*} (s : Finset A) (g : A → Space I J → ℝ)
    (h : ∀ a ∈ s, Piece T r (g a)) : Piece T r (∑ a ∈ s, g a) := by
  induction s using Finset.induction_on with
  | empty => rw [sum_empty]; exact Piece.zero
  | @insert a s ha ih =>
    rw [sum_insert ha]
    exact (h a (mem_insert_self _ _)).add (ih fun i hi => h i (mem_insert_of_mem hi))

theorem Piece.continuousOn (hf : Piece T r f) : ContinuousOn f (ball 0 r) := by
  induction hf with
  | basic g hg hd P =>
    have hc : Continuous (fun x : Space I J => Function.uncurry x) :=
      continuous_pi fun k => (continuous_apply k.2).comp (continuous_apply k.1)
    exact hg.mul (P.continuous_eval.comp hc).continuousOn
  | add _ _ a b => exact a.add b

end SupportTensor
#print axioms SupportTensor.Piece.continuousOn
#print axioms SupportTensor.Piece.sub
