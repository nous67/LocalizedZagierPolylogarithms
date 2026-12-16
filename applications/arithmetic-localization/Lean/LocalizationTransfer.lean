import ArithmeticLocalization
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Tactic
/-!
An alternative to descending on homogeneous components in §2. Each
small coordinate face may use a different outside point. The crucial
uniformity is that the outside point works for the entire face.
-/
open scoped Classical
open MvPolynomial
noncomputable section
namespace ArithmeticLocalization

variable {ι B : Type*} {n : ℕ}

/-- A finite sum of functions involving at most n blocks each. -/
inductive Low (n : ℕ) : ((ι → B) → ℝ) → Prop
  | localTerm (s : Finset ι) (hs : s.card ≤ n) (f : (ι → B) → ℝ)
      (hf : ∀ x y, (∀ i ∈ s, x i = y i) → f x = f y) : Low n f
  | add {f g} (hf : Low n f) (hg : Low n g) : Low n (fun x => f x + g x)

theorem Low.sum {α : Type*} (s : Finset α) (f : α → (ι → B) → ℝ)
    (h : ∀ j ∈ s, Low n (f j)) : Low n (fun x => ∑ j ∈ s, f j x) := by
  induction s using Finset.induction_on with
  | empty => simp; exact .localTerm ∅ (by simp) _ (by simp)
  | @insert j s hj ih =>
    simp only [Finset.sum_insert hj]
    exact .add (h _ (by simp)) (ih fun k hk => h _ (by simp [hk]))

def diff (i : ι) (a b : B) (f : (ι → B) → ℝ) (x : ι → B) :=
  f (Function.update x i a) - f (Function.update x i b)

theorem Low.lower {f : (ι → B) → ℝ} (hf : Low (n+1) f) (i : ι) (a b : B) :
    Low n (diff i a b f) := by
  induction hf with
  | localTerm s hs f h =>
    by_cases hi : i ∈ s
    · apply Low.localTerm (s.erase i) (by rw [Finset.card_erase_of_mem hi]; omega)
      intro x y hxy
      have hu (v : B) : f (Function.update x i v) = f (Function.update y i v) := by
        apply h
        intro j hj
        by_cases he : j = i
        · subst j; simp
        simpa [he] using hxy j (Finset.mem_erase.mpr ⟨he,hj⟩)
      exact congrArg₂ (· - ·) (hu a) (hu b)
    · have he (x : ι → B) : diff i a b f x = 0 := by
        apply sub_eq_zero.mpr; apply h
        intro j hj
        have hji : j ≠ i := by rintro rfl; contradiction
        simp [hji]
      exact .localTerm ∅ (by simp) _ (by intro x y _; rw [he,he])
  | @add f g _ _ ih ik =>
    convert Low.add ih ik using 1
    funext x; simp only [diff]; ring

def FaceZeros (D : ι → B → Prop) (n : ℕ) (f : (ι → B) → ℝ) : Prop :=
  ∀ s : Finset ι, s.card ≤ n →
    ∃ y : ι → B, (∀ i, D i (y i)) ∧
      ∀ x : ι → B, (∀ i, D i (x i)) → (∀ i ∉ s, x i = y i) → f x = 0

theorem face_recovery [Fintype ι] {D : ι → B → Prop} {f : (ι → B) → ℝ}
    (hf : Low n f) (h : FaceZeros D n f) (x : ι → B) (hx : ∀ i, D i (x i)) : f x = 0 := by
  induction n generalizing f x with
  | zero =>
    obtain ⟨y,hy,hz⟩ := h ∅ (by simp)
    have hc : f x = f y := by
      clear h hz
      induction hf with
      | localTerm s hs f he =>
        have hs' : s = ∅ := Finset.card_eq_zero.mp (by omega)
        apply he; simp [hs']
      | add _ _ ih ik => exact congrArg₂ (· + ·) ih ik
    exact hc.trans (hz y hy (by simp))
  | succ n ih =>
    have upd {z : ι → B} (hz : ∀ j, D j (z j)) (i : ι) (a : B) (ha : D i a) :
        ∀ j, D j (Function.update z i a j) := by
      intro j; by_cases hji : j = i
      · subst j; simpa using ha
      simpa [hji] using hz j
    have hd (i : ι) (a b : B) (ha : D i a) (hb : D i b) (z : ι → B) (hz : ∀ j, D j (z j)) :
        f (Function.update z i a) = f (Function.update z i b) := by
      apply sub_eq_zero.mp
      refine ih (hf.lower i a b) ?_ z hz
      intro s hs
      obtain ⟨y,hy,he⟩ := h (insert i s) ((Finset.card_insert_le ..).trans (by omega))
      refine ⟨y,hy,?_⟩
      intro u hu huv
      have hz' (v : B) (hv : D i v) : f (Function.update u i v) = 0 := by
        apply he _ (upd hu i v hv)
        intro j hj
        simp only [Finset.mem_insert,not_or] at hj
        simpa [hj.1] using huv j hj.2
      rw [diff,hz' a ha,hz' b hb,sub_zero]
    obtain ⟨y,hy,he⟩ := h ∅ (by simp)
    have walk (s : Finset ι) (z : ι → B) (hz : ∀ i, D i (z i))
        (hzy : ∀ i ∉ s, z i = y i) : f z = 0 := by
      induction s using Finset.induction_on generalizing z with
      | empty => exact he _ hz hzy
      | @insert i s hi ih' =>
        have hh := hd i (z i) (y i) (hz i) (hy i) z hz
        rw [Function.update_eq_self] at hh
        rw [hh]
        apply ih' _ (upd hz _ _ (hy i))
        intro j hj
        by_cases hji : j = i
        · subst j; simp
        simpa [hji] using hzy j (by simp [hji,hj])
    exact walk Finset.univ x hx (by simp)

def flatten (x : ι → ℝ × ℝ) : Point ι :=
  Sum.elim (fun i => (x i).1) (fun i => (x i).2)

def allowed (s : Finset ι) (i : ι) (v : ℝ × ℝ) :=
  i ∈ s → v.1 = 0 ∨ v.2 = 0 ∨ v.1 = v.2

theorem low_eval (p : Poly ι) (h : p.totalDegree ≤ n) :
    Low n (fun x => eval (flatten x) p) := by
  let idx : ι ⊕ ι → ι := Sum.elim id id
  conv => arg 2; ext x; rw [p.as_sum,eval_sum]
  apply Low.sum
  intro d hd
  refine Low.localTerm (d.support.image idx) ?_ _ ?_
  · refine Finset.card_image_le.trans (le_trans ?_ ((le_totalDegree hd).trans h))
    calc
      d.support.card = ∑ _j ∈ d.support, (1:ℕ) := by simp
      _ ≤ ∑ j ∈ d.support, d j := Finset.sum_le_sum fun j hj =>
        Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hj)
  · intro x y hxy
    simp only [eval_monomial,Finsupp.prod]
    congr 1
    refine Finset.prod_congr rfl fun j hj => ?_
    have eq := hxy (idx j) (Finset.mem_image_of_mem idx hj)
    cases j <;> simp [idx] at eq <;> simp [flatten,eq]

/-- After interpolation in the padding and prescribed exponents, it
suffices to vary at most n coordinate pairs at once. -/
theorem cubic_of_faces [Fintype ι] (s : Finset ι) (p : Poly ι)
    (h : p.totalDegree ≤ n)
    (hf : FaceZeros (allowed s) n (fun x => eval (flatten x) p)) :
    p ∈ relations s := by
  apply (mem_relations_iff _ _).mpr
  intro z hz
  let x : ι → ℝ × ℝ := fun i => (z (.inl i),z (.inr i))
  have e : flatten x = z := by funext i; cases i <;> rfl
  have r := face_recovery (low_eval _ h) hf x (fun i hi => hz i hi)
  rwa [e] at r

end ArithmeticLocalization
#print axioms ArithmeticLocalization.face_recovery
#print axioms ArithmeticLocalization.cubic_of_faces
