import Mathlib
import DepthLift

/-!
# Homogeneous binary bracket tests and the weight projection

A leaf chooses both a homogeneous degree and a covector. At an internal
node the dual of the cobracket is the difference of two concatenations.
All multiplicities are retained, including for equal branch lengths.
-/
noncomputable section
open Finset
namespace GoncharovCut
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 180000

inductive Tree (I A : Type*) where
  | leaf (i : I) (a : A)
  | node (l r : Tree I A)

variable {I A : Type*}

def Tree.size : Tree I A → ℕ
  | .leaf _ _ => 1
  | .node l r => l.size + r.size

def Tree.mass (wt : I → ℕ) : Tree I A → ℕ
  | .leaf i _ => wt i
  | .node l r => mass wt l + mass wt r

theorem Tree.pos (t : Tree I A) : 0 < t.size := by
  induction t with
  | leaf => exact Nat.zero_lt_one
  | node _ _ hl hr => exact Nat.add_pos_left hl _

theorem Tree.bound (wt : I → ℕ) (hw : ∀ i, 2 ≤ wt i) (t : Tree I A) :
    2*t.size ≤ t.mass wt := by
  induction t with
  | leaf i a => simpa [size,mass] using hw i
  | node l r hl hr => simp only [size,mass]; omega

/-- Pairing on all diagonal letters at once. The offset s is zero-based. -/
def Tree.value (v : I → A → ℕ → ℚ) : Tree I A → ℕ → ℚ
  | .leaf i a, s => v i a s
  | .node l r, s =>
      value v l s * value v r (s+l.size) - value v r s * value v l (s+r.size)

variable {p q k : ℕ}

def join (I : Type*) (e : p+q = k) :
    ((Fin p → I) × (Fin q → I)) ≃ (Fin k → I) :=
  (Fin.appendEquiv p q).trans (Equiv.arrowCongr (finCongr e) (Equiv.refl I))

def cat (e : p+q = k) (f : (Fin p → I) → ℚ) (g : (Fin q → I) → ℚ) (m : Fin k → I) :=
  f ((join I e).symm m).1 * g ((join I e).symm m).2

def total (wt : I → ℕ) (m : Fin k → I) := ∑ j, wt (m j)

theorem total_join (wt : I → ℕ) (e : p+q = k) (b : (Fin p → I) × (Fin q → I)) :
    total wt (join I e b) = total wt b.1 + total wt b.2 := by
  subst k
  change (∑ j, wt (Fin.append b.1 b.2 j)) = _
  rw [Fin.sum_univ_add]
  simp [total]

theorem supported_cat (wt : I → ℕ) (e : p+q = k)
    (f : (Fin p → I) → ℚ) (g : (Fin q → I) → ℚ) (u w : ℕ)
    (hf : ∀ m, f m ≠ 0 → total wt m = u)
    (hg : ∀ m, g m ≠ 0 → total wt m = w)
    (m : Fin k → I) (hm : cat e f g m ≠ 0) : total wt m = u+w := by
  obtain ⟨b,rfl⟩ := (join I e).surjective m
  rw [cat,Equiv.symm_apply_apply] at hm
  rw [total_join, hf _ (left_ne_zero_of_mul hm),hg _ (right_ne_zero_of_mul hm)]

theorem sum_cat [Fintype I] [DecidableEq I] (e : p+q = k)
    (f : (Fin p → I) → ℚ) (g : (Fin q → I) → ℚ) :
    ∑ m, cat e f g m = (∑ a, f a) * (∑ b, g b) := by
  rw [← Equiv.sum_comp (join I e), Fintype.sum_prod_type]
  simp only [cat,Equiv.symm_apply_apply,Finset.sum_mul,Finset.mul_sum]
  exact Finset.sum_comm

variable [DecidableEq I]

/-- Pairing on a word with a *fixed* homogeneous weight in every position. -/
def Tree.pair (v : I → A → ℕ → ℚ) : (t : Tree I A) → ℕ → (Fin t.size → I) → ℚ
  | .leaf i a, s, m => if m = (fun _ => i) then v i a s else 0
  | .node l r, s, m =>
      cat (show l.size+r.size = (node l r).size from rfl)
        (pair v l s) (pair v r (s+l.size)) m -
      cat (show r.size+l.size = (node l r).size from Nat.add_comm _ _)
        (pair v r s) (pair v l (s+r.size)) m

theorem Tree.supported (wt : I → ℕ) (v : I → A → ℕ → ℚ) (t : Tree I A)
    (s : ℕ) (m : Fin t.size → I) (hm : t.pair v s m ≠ 0) :
    total wt m = t.mass wt := by
  induction t generalizing s with
  | leaf i a =>
    rw [pair] at hm
    by_cases he : m = (fun _ => i)
    · rw [he]; simp [total,size,mass]
    · simp [he] at hm
  | node l r hl hr =>
    rw [pair] at hm
    have h := sub_ne_zero.mp hm
    by_cases he : cat (show l.size+r.size = (node l r).size from rfl)
        (l.pair v s) (r.pair v (s+l.size)) m = 0
    · rw [mass,Nat.add_comm]
      exact supported_cat wt _ _ _ _ _ (hr s) (hl (s+r.size)) m
        (fun hc => h (he.trans hc.symm))
    · exact supported_cat wt _ _ _ _ _ (hl s) (hr (s+l.size)) m he

variable [Fintype I]

theorem Tree.sum_pair (v : I → A → ℕ → ℚ) (t : Tree I A) (s : ℕ) :
    ∑ m, t.pair v s m = t.value v s := by
  induction t generalizing s with
  | leaf i a => simp [pair,value]
  | node l r hl hr =>
    simp only [pair,Finset.sum_sub_distrib,sum_cat,hl,hr,value]

theorem Tree.project (wt : I → ℕ) (v : I → A → ℕ → ℚ) (t : Tree I A) (s : ℕ)
    (n : ℕ) (hn : n = t.mass wt) :
    ∑ m ∈ DepthLift.patterns wt n t.size, t.pair v s m = t.value v s := by
  rw [← sum_pair v t s]
  apply Finset.sum_subset (Finset.filter_subset _ _)
  intro m _ hm
  by_contra h
  exact hm (Finset.mem_filter.mpr ⟨Finset.mem_univ _,(t.supported wt v s m h).trans hn.symm⟩)

end GoncharovCut
#print axioms GoncharovCut.Tree.bound
#print axioms GoncharovCut.Tree.project
