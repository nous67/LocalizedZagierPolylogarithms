import GoncharovCutShuffle

/-!
# The right Dynkin operator as a weighted unshuffle

Putting the length on the left subword and the signed reversal on the
right gives the right-nested commutator. This proof works on arbitrary
words and arbitrary rational tests, without choosing a basis of Lie words.
-/
noncomputable section
namespace GoncharovCut

variable {I A α : Type*}

theorem unshuffle_add (w : List α) (F G : List α → List α → ℚ) :
    unshuffle w (fun p q => F p q + G p q) = unshuffle w F + unshuffle w G := by
  induction w generalizing F G with
  | nil => rfl
  | cons _ _ ih =>
    simp only [unshuffle,ih]
    abel

theorem unshuffle_neg (w : List α) (F : List α → List α → ℚ) :
    unshuffle w (fun p q => -F p q) = -unshuffle w F := by
  induction w generalizing F with
  | nil => rfl
  | cons _ _ ih =>
    simp only [unshuffle,ih]
    abel

/-- The convolution of the identity with signed reversal. -/
def antiSum (w : List α) (F : List α → ℚ) : ℚ :=
  unshuffle w (fun p q => (-1 : ℚ)^q.length * F (p ++ q.reverse))

theorem antiSum_cons (x : α) (w : List α) (F : List α → ℚ) :
    antiSum (x::w) F = antiSum w (fun s => F (x::s)) - antiSum w (fun s => F (s ++ [x])) := by
  simp only [antiSum,unshuffle,List.cons_append,List.reverse_cons,List.append_assoc,
    List.length_cons,pow_succ,mul_neg_one,neg_mul,unshuffle_neg,sub_eq_add_neg]

theorem antiSum_zero (w : List α) (hne : w ≠ []) (F : List α → ℚ) : antiSum w F = 0 := by
  induction w generalizing F with
  | nil => exact (hne rfl).elim
  | cons x w ih =>
    rw [antiSum_cons]
    by_cases hw : w = []
    · subst w
      simp [antiSum,unshuffle]
    · rw [ih hw,ih hw,sub_self]

/-- Length on the first side of the split gives the right-normed convention. -/
def rightDyn (w : List (I × A)) (F : List (I × A) → ℚ) : ℚ :=
  unshuffle w (fun p q => (p.length : ℚ) * (-1:ℚ)^q.length * F (p ++ q.reverse))

theorem rightDyn_singleton (x : I × A) (F : List (I × A) → ℚ) :
    rightDyn [x] F = F [x] := by
  simp [rightDyn,unshuffle]

theorem rightDyn_cons (x : I × A) (w : List (I × A)) (hne : w ≠ [])
    (F : List (I × A) → ℚ) :
    rightDyn (x::w) F =
      rightDyn w (fun s => F (x::s)) - rightDyn w (fun s => F (s ++ [x])) := by
  have e : rightDyn (x::w) F = rightDyn w (fun s => F (x::s)) +
      antiSum w (fun s => F (x::s)) - rightDyn w (fun s => F (s ++ [x])) := by
    simp only [rightDyn,antiSum,unshuffle,List.cons_append,List.reverse_cons,
      List.append_assoc,List.length_cons,Nat.cast_add,Nat.cast_one,add_mul,one_mul,
      pow_succ,mul_one,mul_neg,neg_mul,unshuffle_add,unshuffle_neg,sub_eq_add_neg]
  rw [e,antiSum_zero w hne,add_zero]

private def rightTreeAux : I × A → List (I × A) → Tree I A
  | x, [] => .leaf x.1 x.2
  | x, y::ys => .node (.leaf x.1 x.2) (rightTreeAux y ys)

/-- The right-nested tree in the given word order. -/
def rightTree : (w : List (I × A)) → w ≠ [] → Tree I A
  | [], h => (h rfl).elim
  | x::w, _ => rightTreeAux x w

theorem rightTree_cons (x : I × A) (w : List (I × A)) (hne : w ≠ []) :
    rightTree (x::w) (by simp) = .node (.leaf x.1 x.2) (rightTree w hne) := by
  cases w with
  | nil => exact (hne rfl).elim
  | cons => rfl

theorem rightTree_size (w : List (I × A)) (hne : w ≠ []) :
    (rightTree w hne).size = w.length := by
  induction w with
  | nil => exact (hne rfl).elim
  | cons x w ih =>
    by_cases hw : w = []
    · subst w
      rfl
    · rw [rightTree_cons x w hw,Tree.size,Tree.size,ih hw,List.length_cons,Nat.add_comm]

theorem rightTree_mass (wt : I → ℕ) (w : List (I × A)) (hne : w ≠ []) :
    (rightTree w hne).mass wt = (w.map (fun z => wt z.1)).sum := by
  induction w with
  | nil => exact (hne rfl).elim
  | cons x w ih =>
    by_cases hw : w = []
    · subst w
      simp [rightTree,rightTreeAux,Tree.mass]
    · rw [rightTree_cons x w hw,Tree.mass,Tree.mass,ih hw,List.map_cons,List.sum_cons]

theorem evalLie_rightTree {V : Type*} [AddCommGroup V] (B : V → V → V)
    (f : I → A → V) (w : List (I × A)) (hne : w ≠ []) :
    (rightTree w hne).evalLie B f = rightNorm B f w := by
  induction w with
  | nil => exact (hne rfl).elim
  | cons x w ih =>
    by_cases hw : w = []
    · subst w
      rfl
    · have h : w.isEmpty = false := by cases w <;> simp_all
      rw [rightTree_cons x w hw,Tree.evalLie,Tree.evalLie,ih hw,rightNorm,h,if_neg (by decide)]

theorem rightDyn_eq_expand (w : List (I × A)) (hne : w ≠ []) (F : List (I × A) → ℚ) :
    rightDyn w F = (rightTree w hne).expand F := by
  induction w generalizing F with
  | nil => exact (hne rfl).elim
  | cons x w ih =>
    by_cases hw : w = []
    · subst w
      rw [rightDyn_singleton]
      rfl
    · rw [rightDyn_cons x w hw,rightTree_cons x w hw,Tree.expand,ih hw,ih hw]
      rfl

theorem rightDyn_tree (w : List (I × A)) (hne : w ≠ []) :
    ∃ t : Tree I A, ∀ F, rightDyn w F = t.expand F :=
  ⟨rightTree w hne,rightDyn_eq_expand w hne⟩

/-- On a primitive expansion the right Dynkin operator acts by length. -/
theorem Tree.expand_rightDyn (t : Tree I A) (F : List (I × A) → ℚ) :
    t.expand (fun w => rightDyn w F) = (t.size : ℚ) * t.expand F := by
  simp only [rightDyn,Tree.primitive,List.length_nil,Nat.cast_zero,zero_mul,
    pow_zero,mul_one,List.reverse_nil,List.append_nil,Tree.expand_zero,add_zero]
  refine Eq.trans ?_ (t.expand_map (AddMonoidHom.mk' (fun a : ℚ => (t.size:ℚ) * a)
    (mul_add _)) F)
  refine t.expand_congr _ _ fun w h => ?_
  rw [h]
  rfl

end GoncharovCut
#print axioms GoncharovCut.Tree.expand_rightDyn
#print axioms GoncharovCut.antiSum_zero
#print axioms GoncharovCut.rightDyn_cons
#print axioms GoncharovCut.rightTree_size
#print axioms GoncharovCut.rightTree_mass
#print axioms GoncharovCut.evalLie_rightTree
#print axioms GoncharovCut.rightDyn_tree
