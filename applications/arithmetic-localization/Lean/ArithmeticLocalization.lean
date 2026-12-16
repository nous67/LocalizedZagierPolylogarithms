import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Data.Real.Basic
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.Tactic.Ring

/-!
The algebraic part of arithmetic localization, §§1–2. A finite set of
indices represents prime coordinates. Other indices are unconstrained
(for example, coordinates in a basis of the unit group).
-/
noncomputable section
open MvPolynomial
open scoped Classical
namespace ArithmeticLocalization

variable {ι : Type*}
abbrev Point (ι : Type*) := ι ⊕ ι → ℝ
abbrev Poly (ι : Type*) := MvPolynomial (ι ⊕ ι) ℝ

def cubic (i : ι) : Poly ι :=
  X (.inl i) * X (.inr i) * (X (.inl i) - X (.inr i))

def locus (s : Finset ι) (z : Point ι) : Prop :=
  ∀ i ∈ s, z (.inl i) = 0 ∨ z (.inr i) = 0 ∨ z (.inl i) = z (.inr i)

def relations (s : Finset ι) : Ideal (Poly ι) := Ideal.span (cubic '' (s : Set ι))

theorem eval_zero {s : Finset ι} {z : Point ι} (hz : locus s z)
    {p : Poly ι} (hp : p ∈ relations s) : eval z p = 0 := by
  have h : relations s ≤ RingHom.ker (eval z) := by
    apply Ideal.span_le.mpr
    rintro _ ⟨i,hi,rfl⟩
    rw [SetLike.mem_coe,RingHom.mem_ker]
    rcases hz i hi with h|h|h <;> simp [cubic,h]
  exact RingHom.mem_ker.mp (h hp)

private def replaceAt {σ : Type*} [DecidableEq σ] (j : σ) (q : MvPolynomial σ ℝ) :=
  eval₂Hom C (Function.update X j q)

private theorem replace_eval {σ : Type*} [DecidableEq σ] (j : σ) (p q : MvPolynomial σ ℝ) (z : σ → ℝ) :
    eval z (replaceAt j q p) = eval (Function.update z j (eval z q)) p := by
  have e : (eval z).comp (replaceAt j q) = eval (Function.update z j (eval z q)) := by
    apply MvPolynomial.ringHom_ext
    · intro r; simp [replaceAt]
    · intro i
      by_cases hi : i = j <;> simp [replaceAt,hi]
  exact DFunLike.congr_fun e p

private theorem split_var {σ : Type*} [DecidableEq σ] (j : σ) (p q : MvPolynomial σ ℝ) :
    ∃ a, p = replaceAt j q p + (X j - q) * a := by
  let I : Ideal (MvPolynomial σ ℝ) := Ideal.span {X j - q}
  let m := Ideal.Quotient.mk I
  have e : m = m.comp (replaceAt j q) := by
    apply MvPolynomial.ringHom_ext
    · intro r; simp [replaceAt]
    · intro i
      by_cases hi : i = j
      · subst i
        simp only [RingHom.comp_apply,replaceAt,eval₂Hom_X',Function.update_self]
        exact Ideal.Quotient.eq.mpr (Ideal.subset_span (Set.mem_singleton _))
      · simp [replaceAt,hi]
  have h : p - replaceAt j q p ∈ I := Ideal.Quotient.eq.mp (DFunLike.congr_fun e p)
  obtain ⟨a,ha⟩ := Ideal.mem_span_singleton.mp h
  exact ⟨a,by rw [← ha,add_sub_cancel]⟩

/-- A polynomial identity on a parametrized line extends through the
exceptional point. Only the positive half-line is required. -/
private theorem extend {σ : Type*} (p : MvPolynomial σ ℝ)
    (v : σ → MvPolynomial Unit ℝ)
    (h : ∀ t : ℝ, 0 < t → eval (fun i => eval (fun _ => t) (v i)) p = 0) :
    eval (fun i => eval (fun _ => (0:ℝ)) (v i)) p = 0 := by
  have he (x : Unit → ℝ) :
      (eval x).comp (eval₂Hom C v) = eval (fun i => eval x (v i)) := by
    apply MvPolynomial.ringHom_ext <;> intro i <;> simp
  have hz : eval₂Hom C v p = 0 := by
    apply MvPolynomial.funext_set (fun _ => Set.Ioi (0:ℝ)) (fun _ => Set.Ioi_infinite _)
    intro x hx
    rw [map_zero,← RingHom.comp_apply,he]
    have ex : x = fun _ => x () := by funext i; cases i; rfl
    exact ex.symm ▸ h (x ()) (hx () (Set.mem_univ _))
  rw [← he,RingHom.comp_apply,hz,map_zero]

private theorem vary (s : Finset ι) (z : Point ι) (hz : locus s z) (i : ι) (hi : i ∉ s)
    (a b : ℝ) : locus s (Function.update (Function.update z (.inl i) a) (.inr i) b) := by
  intro j hj
  have h : j ≠ i := by rintro rfl; contradiction
  simpa [h] using hz j hj

private theorem erase_line (p : Poly ι) (z : Point ι) (i : ι) (diag : Bool)
    (h : ∀ t : ℝ, t ≠ 0 →
      eval (Function.update (Function.update z (.inl i) t) (.inr i) (if diag then t else 0)) p = 0) :
    eval (Function.update (Function.update z (.inl i) 0) (.inr i) 0) p = 0 := by
  let v : ι ⊕ ι → MvPolynomial Unit ℝ :=
    Function.update (Function.update (fun j => C (z j)) (.inl i) (X ())) (.inr i)
      (if diag then X () else 0)
  have hv (t : ℝ) : (fun j => eval (fun _ => t) (v j)) =
      Function.update (Function.update z (.inl i) t) (.inr i) (if diag then t else 0) := by
    funext j
    rcases j with j|j <;> by_cases hj : j = i <;> cases diag <;> simp [v,Function.update_apply,hj]
  have he := extend p v (by intro t ht; rw [hv]; exact h _ ht.ne')
  simpa only [hv,ite_self] using he

/-- The full vanishing ideal of the product of the three local lines.
No degree bound, field comparison or counting estimate is needed. -/
theorem mem_relations_iff (s : Finset ι) (p : Poly ι) :
    p ∈ relations s ↔ ∀ z, locus s z → eval z p = 0 := by
  refine ⟨fun hp _ hz => eval_zero hz hp, ?_⟩
  induction s using Finset.induction_on generalizing p with
  | empty =>
    intro h
    have he : p = 0 := MvPolynomial.funext (by
      intro z; rw [map_zero]; exact h z (by simp [locus]))
    rw [he]; exact Ideal.zero_mem _
  | @insert i s hi ih =>
    intro h
    let x : ι ⊕ ι := .inl i
    let y : ι ⊕ ι := .inr i
    have xy : x ≠ y := by simp [x,y]
    have yx := Ne.symm xy
    have lift : relations s ≤ relations (insert i s) := by
      apply Ideal.span_mono
      exact Set.image_mono (by intro j hj; exact Finset.mem_insert_of_mem hj)
    have start (z : Point ι) (hz : locus s z)
        (he : z x = 0 ∨ z y = 0 ∨ z x = z y) : eval z p = 0 := by
      apply h; intro j hj
      rcases Finset.mem_insert.mp hj with rfl|hj
      · exact he
      · exact hz j hj
    have single (z : Point ι) (hz : locus s z) (j) (hj : j = x ∨ j = y) (t : ℝ) :
        locus s (Function.update z j t) := by
      intro l hl
      have hli : l ≠ i := by rintro rfl; contradiction
      rcases hj with rfl|rfl <;> simpa [x,y,Function.update_apply,hli] using hz l hl
    obtain ⟨a,ha⟩ := split_var x p 0
    rw [sub_zero] at ha
    have hp : replaceAt x 0 p ∈ relations s := by
      apply ih
      intro z hz
      rw [replace_eval,map_zero]
      exact start _ (single z hz x (.inl rfl) _) (.inl (Function.update_self ..))
    have step (z : Point ι) (hz : locus s z) (hy : z y = 0 ∨ z x = z y)
        (hx : z x ≠ 0) : eval z a = 0 := by
      have f := start z hz (.inr hy)
      rw [ha,map_add,map_mul,eval_X,eval_zero hz hp,zero_add] at f
      exact (mul_eq_zero.mp f).resolve_left hx
    have all (z : Point ι) (hz : locus s z) (hy : z y = 0 ∨ z x = z y) :
        eval z a = 0 := by
      by_cases hx : z x = 0
      · have hy0 : z y = 0 := hy.elim id (fun e => e.symm.trans hx)
        have f := erase_line a z i false (by
          intro t ht
          apply step _ (vary s z hz i hi _ _) (.inl (by simp [y]))
          simpa [x] using ht)
        change eval (Function.update (Function.update z x 0) y 0) a = 0 at f
        have ex : Function.update z x 0 = z := Function.update_eq_self_iff.mpr hx.symm
        have ey : Function.update z y 0 = z := Function.update_eq_self_iff.mpr hy0.symm
        rwa [ex,ey] at f
      exact step z hz hy hx
    obtain ⟨b,hb⟩ := split_var y a 0
    rw [sub_zero] at hb
    have hq : replaceAt y 0 a ∈ relations s := by
      apply ih
      intro z hz
      rw [replace_eval,map_zero]
      exact all _ (single z hz y (.inr rfl) _) (.inl (Function.update_self ..))
    have diag (z : Point ι) (hz : locus s z) (he : z x = z y)
        (hy : z y ≠ 0) : eval z b = 0 := by
      have f := all z hz (.inr he)
      rw [hb,map_add,map_mul,eval_X,eval_zero hz hq,zero_add] at f
      exact (mul_eq_zero.mp f).resolve_left hy
    obtain ⟨c,hc⟩ := split_var x b (X y)
    have hr : replaceAt x (X y) b ∈ relations s := by
      apply ih
      intro z hz
      rw [replace_eval,eval_X]
      by_cases hy : z y = 0
      · have f := erase_line b z i true (by
          intro t ht
          apply diag _ (vary s z hz i hi _ _) (by simp [x,y])
          simpa [y] using ht)
        change eval (Function.update (Function.update z x 0) y 0) b = 0 at f
        rw [hy]
        have h0 : (Function.update z x 0) y = 0 := by simp [yx,hy]
        rwa [Function.update_eq_self_iff.mpr h0.symm] at f
      exact diag _ (single z hz x (.inl rfl) _) (by simp [yx]) (by simpa [yx] using hy)
    have hg : cubic i ∈ relations (insert i s) :=
      Ideal.subset_span ⟨i,Finset.mem_insert_self ..,rfl⟩
    rw [ha,hb,hc,mul_add,mul_add,mul_add]
    refine Ideal.add_mem _ (lift hp) (Ideal.add_mem _ (Ideal.mul_mem_left _ _ (lift hq))
      (Ideal.add_mem _ (Ideal.mul_mem_left _ _ (Ideal.mul_mem_left _ _ (lift hr))) ?_))
    rw [← mul_assoc,← mul_assoc]
    exact Ideal.mul_mem_right _ _ hg

end ArithmeticLocalization
#print axioms ArithmeticLocalization.mem_relations_iff
