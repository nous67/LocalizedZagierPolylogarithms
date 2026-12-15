import GoncharovCutDynkin

/-!
# Bracket expansions kill shuffle products

An unshuffle assigns each position independently to the left or right
subword. The resulting sum retains all multiplicities. For a signed tree
expansion only the two assignments with an empty side survive. This gives
the shuffle relation without any restrictions on repeated labels.
-/
noncomputable section
namespace GoncharovCut

variable {I A α V : Type*} [AddCommGroup V]

/-- Sum over all ordered bipartitions, in the original order on both sides. -/
def unshuffle : List α → (List α → List α → V) → V
  | [], F => F [] []
  | a :: w, F => unshuffle w (fun p q => F (a :: p) q) +
                  unshuffle w (fun p q => F p (a :: q))

theorem unshuffle_append (u v : List α) (F : List α → List α → V) :
    unshuffle (u ++ v) F =
      unshuffle u (fun p q => unshuffle v (fun r s => F (p ++ r) (q ++ s))) := by
  induction u generalizing F with
  | nil => rfl
  | cons a u ih => simp only [List.cons_append,unshuffle,ih]

namespace Tree

theorem expand_plus (t : Tree I A) (F G : List (I × A) → V) :
    t.expand (fun w => F w + G w) = t.expand F + t.expand G := by
  induction t generalizing F G with
  | leaf => rfl
  | node l r hl hr =>
    simp only [expand,hl,hr]
    abel

theorem expand_sub (t : Tree I A) (F G : List (I × A) → V) :
    t.expand (fun w => F w - G w) = t.expand F - t.expand G := by
  induction t generalizing F G with
  | leaf => rfl
  | node l r hl hr =>
    simp only [expand,hl,hr]
    abel

theorem expand_zero (t : Tree I A) : t.expand (fun _ => (0 : V)) = 0 := by
  induction t with
  | leaf => rfl
  | node l r hl hr => simp only [expand,hl,hr,sub_self]

theorem expand_swap (l r : Tree I A) (F : List (I × A) → List (I × A) → V) :
    l.expand (fun p => r.expand (fun q => F p q)) =
      r.expand (fun q => l.expand (fun p => F p q)) := by
  induction l generalizing F with
  | leaf => rfl
  | node a b ha hb => simp only [expand,ha,hb,expand_sub]

theorem expand_inside_unshuffle (t : Tree I A) (u : List α)
    (F : List (I × A) → List α → List α → V) :
    t.expand (fun w => unshuffle u (F w)) =
      unshuffle u (fun p q => t.expand (fun w => F w p q)) := by
  induction u generalizing F with
  | nil => rfl
  | cons a u ih =>
    rw [unshuffle]
    simp only [unshuffle,expand_plus]
    rw [ih (fun w p q => F w (a :: p) q),ih (fun w p q => F w p (a :: q))]

private def PrimitiveTest (t : Tree I A) (V : Type*) [AddCommGroup V] : Prop :=
  ∀ F : List (I × A) → List (I × A) → V, t.expand (fun w => unshuffle w F) =
    t.expand (fun w => F w []) + t.expand (fun w => F [] w)

private theorem primitive_concat (l r : Tree I A) (hl : l.PrimitiveTest V)
    (hr : r.PrimitiveTest V) (F : List (I × A) → List (I × A) → V) :
    l.expand (fun p => r.expand (fun q => unshuffle (p ++ q) F)) =
      (l.expand (fun p => r.expand (fun q => F (p ++ q) [])) +
        l.expand (fun p => r.expand (fun q => F p q))) +
      (l.expand (fun p => r.expand (fun q => F q p)) +
        l.expand (fun p => r.expand (fun q => F [] (p ++ q)))) := by
  have h (p : List (I × A)) :
      r.expand (fun q => unshuffle (p ++ q) F) =
        unshuffle p (fun a b => r.expand (fun q => F (a ++ q) b) +
          r.expand (fun q => F a (b ++ q))) := by
    simp only [unshuffle_append]
    rw [r.expand_inside_unshuffle p (fun q a b =>
      unshuffle q (fun c d => F (a ++ c) (b ++ d)))]
    unfold PrimitiveTest at hr
    simp only [hr,List.append_nil]
  unfold PrimitiveTest at hl
  simp only [h,hl,List.nil_append,expand_plus]

/-- Primitive elements are closed under the commutator. The two mixed
terms in each order of concatenation cancel in the signed difference. -/
theorem primitive (t : Tree I A) (F : List (I × A) → List (I × A) → V) :
    t.expand (fun w => unshuffle w F) =
      t.expand (fun w => F w []) + t.expand (fun w => F [] w) := by
  induction t generalizing F with
  | leaf => rfl
  | node l r hl hr =>
    simp only [expand,primitive_concat l r hl hr,primitive_concat r l hr hl]
    rw [l.expand_swap r F,l.expand_swap r (fun p q => F q p)]
    abel

theorem kill_unshuffle (t : Tree I A) (F : List (I × A) → List (I × A) → V)
    (hl : ∀ w, F [] w = 0) (hr : ∀ w, F w [] = 0) :
    t.expand (fun w => unshuffle w F) = 0 := by
  simp only [primitive,hl,hr,expand_zero,zero_add]

theorem shuffle_products (t : Tree I A) (v u : I → A → ℕ → ℚ) (k l : ℕ)
    (hk : 0 < k) (hl : 0 < l) :
    t.expand (fun w => unshuffle w (fun p q =>
      if p.length = k ∧ q.length = l then wordValue v p 0 * wordValue u q 0 else 0)) = 0 := by
  apply kill_unshuffle
  · intro w
    rw [if_neg (fun h => hk.ne h.1)]
  · intro w
    rw [if_neg (fun h => hl.ne h.2)]

end Tree
end GoncharovCut

#print axioms GoncharovCut.Tree.primitive
#print axioms GoncharovCut.Tree.kill_unshuffle
#print axioms GoncharovCut.Tree.shuffle_products

namespace GoncharovCut

variable {I A α β : Type*}

/-- All interleavings preserving the orders on both sides, with repetitions. -/
def shuffles : List β → List β → List (List β)
  | [], q => [q]
  | a :: p, [] => [a :: p]
  | a :: p, b :: q =>
      (shuffles p (b :: q)).map (a :: ·) ++ (shuffles (a :: p) q).map (b :: ·)
termination_by p q => p.length + q.length

theorem shuffles_length (p q r : List β) (hr : r ∈ shuffles p q) :
    r.length = p.length + q.length := by
  induction p, q using shuffles.induct generalizing r with
  | case1 q => simp [shuffles] at hr; simp [hr]
  | case2 a p => simp [shuffles] at hr; simp [hr]
  | case3 a p b q ih₁ ih₂ =>
    rw [shuffles,List.mem_append] at hr
    rcases hr with h|h
    · obtain ⟨s,hs,rfl⟩ := List.mem_map.mp h
      rw [List.length_cons,ih₁ s hs,List.length_cons,List.length_cons]
      omega
    · obtain ⟨s,hs,rfl⟩ := List.mem_map.mp h
      rw [List.length_cons,ih₂ s hs,List.length_cons,List.length_cons]
      omega

variable (φ : α → β → ℚ)

/-- Pair words slot by slot, with zero pairing in different lengths. -/
def pairing : List α → List β → ℚ
  | [], [] => 1
  | x :: w, y :: r => φ x y * pairing w r
  | _, _ => 0

theorem unshuffle_zero (w : List α) : unshuffle w (fun _ _ => (0 : ℚ)) = 0 := by
  induction w <;> simp_all [unshuffle]

theorem unshuffle_mul (w : List α) (c : ℚ) (F : List α → List α → ℚ) :
    unshuffle w (fun u v => c * F u v) = c * unshuffle w F := by
  induction w generalizing F with
  | nil => rfl
  | cons _ _ ih => simp only [unshuffle,ih,mul_add]

/-- Duality between unshuffle on a word of tests and ordinary interleaving
on the two input lists. -/
theorem unshuffle_pairing (w : List α) (p q : List β) :
    unshuffle w (fun u v => pairing φ u p * pairing φ v q) =
      ((shuffles p q).map (pairing φ w)).sum := by
  induction w generalizing p q with
  | nil =>
    cases p <;> cases q <;> simp [unshuffle,pairing,shuffles,Function.comp_def]
  | cons x w ih =>
    have left (a : β) (p q : List β) :
        unshuffle w (fun u v => pairing φ (x::u) (a::p) * pairing φ v q) =
          ((shuffles p q).map (fun r => pairing φ (x::w) (a::r))).sum := by
      simp only [pairing,mul_assoc,unshuffle_mul,ih,List.sum_map_mul_left]
    have right (b : β) (p q : List β) :
        unshuffle w (fun u v => pairing φ u p * pairing φ (x::v) (b::q)) =
          ((shuffles p q).map (fun r => pairing φ (x::w) (b::r))).sum := by
      simp only [pairing,mul_left_comm _ (φ x b),unshuffle_mul,ih,List.sum_map_mul_left]
    rw [unshuffle]
    cases p with
    | nil =>
      cases q with
      | nil => simp [pairing,unshuffle_zero,shuffles]
      | cons b q => rw [right]; simp [pairing,unshuffle_zero,shuffles]
    | cons a p =>
      cases q with
      | nil =>
        rw [left]
        have hnil : shuffles p ([] : List β) = [p] := by cases p <;> rw [shuffles]
        simp [pairing,unshuffle_zero,shuffles,hnil]
      | cons b q =>
        rw [left,right,shuffles.eq_3,List.map_append,List.sum_append,
          List.map_map,List.map_map]
        rfl

theorem Tree.expand_list_sum (t : Tree I A) (L : List β)
    (F : List (I × A) → β → ℚ) :
    t.expand (fun w => (L.map (F w)).sum) = (L.map fun a => t.expand (fun w => F w a)).sum := by
  induction L with
  | nil => simp [expand_zero]
  | cons a L ih => simp only [List.map_cons,List.sum_cons,expand_plus,ih]

theorem Tree.shuffle_pairing (t : Tree I A) (v : (I × A) → β → ℚ)
    (p q : List β) (hp : p ≠ []) (hq : q ≠ []) :
    ((shuffles p q).map (fun r => t.expand (fun w => pairing v w r))).sum = 0 := by
  rw [← t.expand_list_sum (shuffles p q) (pairing v)]
  simp only [← unshuffle_pairing]
  apply kill_unshuffle
  · intro w
    cases p <;> simp_all [pairing]
  · intro w
    cases q <;> simp_all [pairing]

end GoncharovCut
#print axioms GoncharovCut.Tree.shuffle_pairing

namespace GoncharovCut
variable {I A β : Type*} (v : (I × A) → β → ℚ)

def sequence (r : List β) (i : I) (a : A) (j : ℕ) : ℚ :=
  (r[j]?).elim 0 (v (i,a))

theorem wordValue_pairing (w : List (I × A)) (p r : List β) (hw : w.length = r.length) :
    wordValue (sequence v (p ++ r)) w p.length = pairing v w r := by
  induction w generalizing p r with
  | nil =>
    have h : r = [] := List.length_eq_zero_iff.mp hw.symm
    subst r
    rfl
  | cons x w ih =>
    cases r with
    | nil => simp at hw
    | cons b r =>
      rw [wordValue,pairing]
      have h : sequence v (p ++ b :: r) x.1 x.2 p.length = v x b := by
        simp [sequence]
      rw [h]
      apply congrArg (v x b * ·)
      simpa [List.append_assoc] using ih (p ++ [b]) r (by simpa using hw)

/-- An ordinary shuffle relation for the exact tree tests used by the
weight projection. The same input sequence may occur repeatedly. -/
theorem Tree.shuffle_value (t : Tree I A) (p q : List β) (hp : p ≠ []) (hq : q ≠ [])
    (h : t.size = p.length + q.length) :
    ((shuffles p q).map (fun r => t.value (sequence v r) 0)).sum = 0 := by
  refine Eq.trans ?_ (t.shuffle_pairing v p q hp hq)
  apply congrArg List.sum
  refine List.map_congr_left fun r hr => ?_
  rw [← t.expand_value]
  refine t.expand_congr _ _ fun w hw => ?_
  exact wordValue_pairing v w [] r (hw.trans (h.trans (shuffles_length p q r hr).symm))

end GoncharovCut
#print axioms GoncharovCut.Tree.shuffle_value
