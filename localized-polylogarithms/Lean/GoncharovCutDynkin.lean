import GoncharovCutTree

/-!
# The Dynkin--Specht--Wever identity for binary bracket trees

A signed expansion is evaluated against a function on words. This retains
the multiplicity of a word even when the same label occurs at many leaves.
The proof needs only additivity in the right variable, antisymmetry, and
the derivation form of Jacobi. Neither freeness nor finite dimension is used.
-/
noncomputable section
namespace GoncharovCut

variable {I A V W : Type*} [AddCommGroup V] [AddCommGroup W]

/-- Apply a test to every word in the associative expansion of a bracket.
A node contributes its two concatenations with opposite signs. -/
def Tree.expand (t : Tree I A) (F : List (I × A) → V) : V :=
  match t with
  | .leaf i a => F [(i,a)]
  | .node l r => l.expand (fun p => r.expand (fun q => F (p ++ q))) -
                  r.expand (fun q => l.expand (fun p => F (q ++ p)))

theorem Tree.expand_map (t : Tree I A) (u : V →+ W) (F : List (I × A) → V) :
    t.expand (fun w => u (F w)) = u (t.expand F) := by
  induction t generalizing F with
  | leaf => rfl
  | node l r hl hr => simp only [expand,hl,hr,map_sub]

theorem Tree.expand_congr (t : Tree I A) (F G : List (I × A) → V)
    (h : ∀ w, w.length = t.size → F w = G w) : t.expand F = t.expand G := by
  induction t generalizing F G with
  | leaf i a => exact h [(i,a)] rfl
  | node l r hl hr =>
    rw [expand,expand]
    refine congrArg₂ (· - ·) (hl _ _ fun p hp => hr _ _ fun q hq => h _ ?_)
      (hr _ _ fun q hq => hl _ _ fun p hp => h _ ?_)
    · rw [List.length_append,hp,hq,size]
    · rw [List.length_append,hp,hq,size,Nat.add_comm]

variable (B : V → V → V) (f : I → A → V)

/-- Bracket the given labels in the tree order. -/
def Tree.evalLie : Tree I A → V
  | .leaf i a => f i a
  | .node l r => B (evalLie l) (evalLie r)

/-- A word acts by its successive adjoint operators. -/
def adWord (w : List (I × A)) (z : V) : V :=
  w.foldr (fun x y => B (f x.1 x.2) y) z

/-- A nonempty word is bracketed from the right. -/
def rightNorm : List (I × A) → V
  | [] => 0
  | x :: xs => if xs.isEmpty then f x.1 x.2 else B (f x.1 x.2) (rightNorm xs)

theorem rightNorm_append (p q : List (I × A)) (hq : q ≠ []) :
    rightNorm B f (p ++ q) = adWord B f p (rightNorm B f q) := by
  induction p with
  | nil => rfl
  | cons x p ih =>
    have he : (p ++ q).isEmpty = false := by
      cases p with
      | nil => cases q <;> simp_all
      | cons => rfl
    rw [List.cons_append,rightNorm,he,if_neg (by decide),ih]
    rfl

variable (ha : ∀ x y z, B x (y+z) = B x y + B x z)
    (hs : ∀ x y, B x y = -B y x)
    (hj : ∀ x y z, B x (B y z) = B (B x y) z + B y (B x z))

include ha in
theorem adWord_add (p : List (I × A)) (x y : V) :
    adWord B f p (x+y) = adWord B f p x + adWord B f p y := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    change B _ (adWord B f p (x+y)) = _
    rw [ih,ha]
    rfl

include ha in
theorem Tree.expand_adWord (t : Tree I A) (p : List (I × A)) (F : List (I × A) → V) :
    t.expand (fun q => adWord B f p (F q)) = adWord B f p (t.expand F) :=
  t.expand_map (AddMonoidHom.mk' _ (adWord_add B f ha p)) F

include ha hj in
theorem Tree.ad_expand (t : Tree I A) (z : V) :
    t.expand (fun p => adWord B f p z) = B (t.evalLie B f) z := by
  induction t generalizing z with
  | leaf => rfl
  | node l r hl hr =>
    have cat (p q : List (I × A)) :
        adWord B f (p ++ q) z = adWord B f p (adWord B f q z) :=
      List.foldr_append
    rw [expand,evalLie]
    simp only [cat,Tree.expand_adWord B f ha,hl,hr]
    exact sub_eq_iff_eq_add.mpr (hj _ _ _)

include ha hj in
theorem Tree.right_product (l r : Tree I A) :
    l.expand (fun p => r.expand (fun q => rightNorm B f (p ++ q))) =
      B (l.evalLie B f) (r.expand (rightNorm B f)) := by
  rw [← l.ad_expand B f ha hj]
  apply l.expand_congr
  intro p _
  rw [← r.expand_adWord B f ha]
  apply r.expand_congr
  intro q hq
  apply rightNorm_append
  rintro rfl
  have := r.pos
  simp only [List.length_nil] at hq
  omega

include ha hs hj in
/-- The right-normed bracketing of the associative expansion of any Lie
monomial is multiplication by its length. -/
theorem Tree.dynkin (t : Tree I A) :
    t.expand (rightNorm B f) = t.size • t.evalLie B f := by
  induction t with
  | leaf i a => rw [size,one_smul]; rfl
  | node l r hl hr =>
    have hmul (x y : V) (n : ℕ) : B x (n • y) = n • B x y :=
      (AddMonoidHom.mk' _ (ha x)).map_nsmul y n
    rw [expand,Tree.right_product B f ha hj,Tree.right_product B f ha hj,hl,hr,
      hmul,hmul,hs (r.evalLie B f) (l.evalLie B f),smul_neg,sub_neg_eq_add,
      size,evalLie,add_smul,add_comm]

end GoncharovCut
#print axioms GoncharovCut.Tree.ad_expand
#print axioms GoncharovCut.Tree.dynkin

namespace GoncharovCut
variable {I A : Type*} (v : I → A → ℕ → ℚ)

/-- Evaluate a list of covectors in order, starting at slot s. -/
def wordValue : List (I × A) → ℕ → ℚ
  | [], _ => 1
  | x :: xs, s => v x.1 x.2 s * wordValue xs (s+1)

theorem wordValue_append (p q : List (I × A)) (s : ℕ) :
    wordValue v (p ++ q) s = wordValue v p s * wordValue v q (s+p.length) := by
  induction p generalizing s with
  | nil => simp [wordValue]
  | cons x p ih =>
    rw [List.cons_append,wordValue,ih,wordValue,List.length_cons,mul_assoc,
      show s+1+p.length = s+(p.length+1) by omega]

theorem Tree.expand_product (l r : Tree I A) (s : ℕ) :
    l.expand (fun p => r.expand (fun q => wordValue v (p ++ q) s)) =
      l.expand (fun p => wordValue v p s) *
      r.expand (fun q => wordValue v q (s+l.size)) := by
  let u := AddMonoidHom.mk'
    (fun a : ℚ => a * r.expand (fun q => wordValue v q (s+l.size)))
    (fun x y => add_mul x y _)
  refine Eq.trans ?_ (l.expand_map u (fun p => wordValue v p s))
  refine l.expand_congr _ _ fun p hp => ?_
  let w := AddMonoidHom.mk' (fun a : ℚ => wordValue v p s * a) (fun x y => mul_add _ x y)
  refine Eq.trans ?_ (r.expand_map w (fun q => wordValue v q (s+l.size)))
  refine r.expand_congr _ _ fun q _ => ?_
  rw [wordValue_append,hp]
  rfl

/-- The tree tests used in the word projection are exactly the signed
associative expansion on elementary tensors of diagonal letters. -/
theorem Tree.expand_value (t : Tree I A) (s : ℕ) :
    t.expand (fun w => wordValue v w s) = t.value v s := by
  induction t generalizing s with
  | leaf i a => simp [expand,wordValue,value]
  | node l r hl hr => rw [expand,expand_product,expand_product,hl,hr,hr,hl,value]

end GoncharovCut
#print axioms GoncharovCut.Tree.expand_value
