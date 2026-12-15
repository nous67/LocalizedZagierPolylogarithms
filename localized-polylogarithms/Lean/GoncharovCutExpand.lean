import GoncharovCutDynkin

/-!
# Ordered homogeneous components of the signed bracket expansion

A weight pattern acts separately at each position. Evaluating on such
restricted letters recovers the fixed-pattern pairing before summing
over homogeneous patterns.
-/

noncomputable section
namespace GoncharovCut
variable {I A : Type*} [DecidableEq I] (v : I → A → ℕ → ℚ) (m : ℕ → I)

def masked (i : I) (a : A) (j : ℕ) : ℚ := if m j = i then v i a j else 0

omit [DecidableEq I] in
theorem cat_pattern {p q k : ℕ} (e : p+q = k) (f : (Fin p → I) → ℚ)
    (g : (Fin q → I) → ℚ) (s : ℕ) :
    cat e f g (fun j => m (s+j.val)) =
      f (fun j => m (s+j.val)) * g (fun j => m (s+p+j.val)) := by
  subst k
  change f (fun j => m (s+j.val)) * g (fun j => m (s+(p+j.val))) = _
  simp only [Nat.add_assoc]

theorem Tree.value_masked (t : Tree I A) (s : ℕ) :
    t.value (masked v m) s = t.pair v s (fun j => m (s+j.val)) := by
  induction t generalizing s with
  | leaf i a =>
    have h : ((fun j : Fin 1 => m (s+j.val)) = fun _ => i) ↔ m s = i := by
      constructor
      · intro he
        exact congrFun he 0
      · intro he
        funext j
        rw [Subsingleton.elim j 0]
        exact he
    simp only [value,pair,size,masked,h]
  | node l r hl hr =>
    rw [value,pair,cat_pattern,cat_pattern,hl,hr,hr,hl]

theorem Tree.expand_pair (t : Tree I A) (s : ℕ) :
    t.expand (fun w => wordValue (masked v m) w s) = t.pair v s (fun j => m (s+j.val)) :=
  (t.expand_value (masked v m) s).trans (t.value_masked v m s)

omit [DecidableEq I] in
theorem wordValue_prod (w : List (I × A)) (s : ℕ) :
    wordValue v w s = ∏ j : Fin w.length, v (w.get j).1 (w.get j).2 (s+j.val) := by
  induction w generalizing s with
  | nil => simp [wordValue]
  | cons x w ih =>
    change _ = ∏ j : Fin (w.length+1), v ((x :: w).get j).1 ((x :: w).get j).2 (s+j.val)
    rw [wordValue, ih, Fin.prod_univ_succ]
    simp [Nat.add_assoc,Nat.add_comm 1]

theorem wordValue_masked (w : List (I × A)) (s : ℕ) :
    wordValue (masked v m) w s =
      if ∀ j : Fin w.length, m (s+j.val) = (w.get j).1 then wordValue v w s else 0 := by
  rw [wordValue_prod,wordValue_prod]
  split
  · next h => exact Finset.prod_congr rfl fun j _ => if_pos (h j)
  · next h =>
      obtain ⟨j,hj⟩ := not_forall.mp h
      exact Finset.prod_eq_zero (Finset.mem_univ j) (if_neg hj)

theorem Tree.expand_pattern (t : Tree I A) (s : ℕ) :
    t.expand (fun w =>
      if ∀ j : Fin w.length, m (s+j.val) = (w.get j).1 then wordValue v w s else 0) =
      t.pair v s (fun j => m (s+j.val)) := by
  simp only [← wordValue_masked, expand_pair]

end GoncharovCut

#print axioms GoncharovCut.Tree.expand_pair
#print axioms GoncharovCut.Tree.expand_pattern
