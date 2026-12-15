import GoncharovCutRaw

/-!
# The consecutive-zero identity, tested against every homogeneous bracket

After degree selection there is a unique contributing base for each
wedge orientation. The two orientations are subtracted even if the
branch sizes are equal. No distinctness of the values at the vertices
is used.
-/

noncomputable section
open Finset
namespace GoncharovCut
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 230000

theorem oriented_unique (f g : Score) (s p q a b : ℕ)
    (hp : 0 < p) (hq : 0 < q) (hpa : 2*p ≤ a) (hqb : 2*q ≤ b)
    (hf : Homogeneous f p a) (hg : Homogeneous g q b)
    (cyc : ∀ L j, g (L.rotate j) = g L) :
    oriented f g (block s (p+q) (a+b)) =
      f (block (s+q) p a) * g (block s q b) := by
  let L := block s (p+q) (a+b)
  have hkn : p+q ≤ a+b := by omega
  have hlen : L.length = a+b+1 := block_length _ _ _ hkn
  have uniq (j i : ℕ) (hj : j ∈ range L.length) (hi : i ∈ Icc 2 (L.length-3))
      (h : f (left L j i) * g (right L j i) ≠ 0) : i = a ∧ j = q := by
    have h₁ := hf _ (left_ne_zero_of_mul h)
    have h₂ := hg _ (right_ne_zero_of_mul h)
    have hi' := mem_Icc.mp hi
    have hj' := mem_range.mp hj
    have hlen' : i+1 ≤ L.length := by omega
    rw [left_length L j i hlen'] at h₁
    have hia : i = a := by omega
    subst i
    exact ⟨rfl,surviving s p q a b j hp hq hpa hqb (by omega) h₁.2 h₂.2⟩
  have hq' : q ∈ range L.length := mem_range.mpr (by omega)
  have ha : a ∈ Icc 2 (L.length-3) := mem_Icc.mpr (by constructor <;> omega)
  unfold oriented
  rw [sum_eq_single_of_mem q hq']
  · rw [sum_eq_single_of_mem a ha]
    · have eq := right_block s (p+q) (a+b) q a hkn (by omega) (by omega) (by omega)
      rw [← cyc _ (a+b-a-q+1), eq,
          left_block s (p+q) (a+b) q a hkn (by omega) (by omega) (by omega),
          Nat.add_sub_cancel, Nat.add_sub_cancel_left]
    · intro i hi hne
      by_contra he
      exact hne (uniq q i hq' hi he).1
  · intro j hj hne
    apply sum_eq_zero
    intro i hi
    by_contra he
    exact hne (uniq j i hj hi he).2

variable {I A : Type*} (wt : I → ℕ) (hw : ∀ i, 2 ≤ wt i) (D : I → A → Score)
    (hc : ∀ i a L j, D i a (L.rotate j) = D i a L)

/-- The leaf reads the negative of a two-vertex correlator with consecutive zeros. -/
def letters (i : I) (a : A) (s : ℕ) : ℚ := -D i a (block s 1 (wt i))

include hw hc

theorem oriented_block (l r : Tree I A) (s : ℕ) :
    oriented (C wt D l) (C wt D r)
        (block s (l.size+r.size) (l.mass wt+r.mass wt)) =
      C wt D l (block (s+r.size) l.size (l.mass wt)) *
      C wt D r (block s r.size (r.mass wt)) :=
  oriented_unique _ _ _ _ _ _ _ l.pos r.pos (l.bound wt hw) (r.bound wt hw)
    (homogeneous wt D l) (homogeneous wt D r) (C_rotate wt D hc r)

theorem block_value (t : Tree I A) (s : ℕ) :
    -C wt D t (block s t.size (t.mass wt)) = t.value (letters wt D) s := by
  induction t generalizing s with
  | leaf i a =>
    have hh : 1 ≤ wt i := le_trans (by decide : 1 ≤ 2) (hw i)
    simp [C,Tree.size,Tree.mass,Tree.value,letters,block_length _ _ _ hh,nz_block]
  | node l r hl hr =>
    simp only [C,Tree.size,Tree.mass,Tree.value]
    rw [oriented_block wt hw D hc l r, Nat.add_comm l.size r.size,
        Nat.add_comm (l.mass wt) (r.mass wt),oriented_block wt hw D hc r l,
        ← hl,← hl,← hr,← hr]
    ring

theorem equation_twelve [Fintype I] [DecidableEq I] (t : Tree I A) (s : ℕ)
    (n : ℕ) (hn : n = t.mass wt) :
    -C wt D t (block s t.size n) =
      ∑ m ∈ DepthLift.patterns wt n t.size, t.pair (letters wt D) s m := by
  rw [t.project wt _ s n hn,hn]
  exact block_value wt hw D hc t s

end GoncharovCut
#print axioms GoncharovCut.oriented_unique
#print axioms GoncharovCut.block_value
#print axioms GoncharovCut.equation_twelve
