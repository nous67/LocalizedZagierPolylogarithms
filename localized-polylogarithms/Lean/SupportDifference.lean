import SliceDifferences
import SliceDifferentiation

/-!
# Commuting finite difference operators

All shifts act on unrestricted functions. The localized identities below
require information only at the finitely many points actually shifted.
-/
noncomputable section
open Finset SlicePools DirectLabels
namespace SupportDifference
set_option maxHeartbeats 1800000

variable {E : Type*} [AddCommGroup E]

def shift (v : E) : Module.End ℝ (E → ℝ) where
  toFun f x := f (x + v)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def delta (v : E) : Module.End ℝ (E → ℝ) := shift v - 1

def product (vs : List E) : Module.End ℝ (E → ℝ) := (vs.map delta).prod

@[simp] theorem shift_apply (v : E) (f : E → ℝ) (x : E) :
    shift v f x = f (x + v) := rfl

theorem delta_apply (v : E) (f : E → ℝ) (x : E) :
    delta v f x = f (x + v) - f x := rfl

@[simp] theorem product_nil : product ([] : List E) = 1 := rfl

@[simp] theorem product_cons (v : E) (vs : List E) :
    product (v :: vs) = delta v * product vs := rfl

theorem product_append (vs ws : List E) :
    product (vs ++ ws) = product vs * product ws := by simp [product]

theorem product_replicate (v : E) (n : ℕ) :
    product (List.replicate n v) = delta v ^ n := by
  simp [product]

theorem shift_add (v w : E) : shift (v + w) = shift v * shift w := by
  ext f x
  simp [Module.End.mul_apply,add_assoc]

theorem shift_commute (v w : E) : Commute (shift v) (shift w) := by
  show shift v * shift w = shift w * shift v
  rw [← shift_add,← shift_add,add_comm]

theorem delta_commute (v w : E) : Commute (delta v) (delta w) :=
  ((shift_commute v w).sub_left (Commute.one_left _)).sub_right (Commute.one_right _)

theorem product_commute (vs ws : List E) : Commute (product vs) (product ws) :=
  (SliceDifferentiation.commute_product vs delta (fun v =>
    (SliceDifferentiation.commute_product ws delta (delta_commute v)).symm)).symm

variable {C I V : Type} [Fintype C] [DecidableEq C] [DecidableEq I]
    {r : ℕ} {G : Groups C r} {e : I ↪ C} {T : Finset I} [AddCommGroup V]

def moves (p : Plan G e T) (b : I → V) (d : ℕ) : List (I → V) :=
  T.toList.flatMap fun i => (p.pool (e i)).toList.flatMap fun l =>
    List.replicate (d+1) (difference i l (b i))

def pureMoves (T : Finset I) (b : I → V) (n : ℕ) : List (I → V) :=
  T.toList.flatMap fun i => List.replicate n (Pi.single i (b i))

end SupportDifference
#print axioms SupportDifference.product_commute
#print axioms SupportDifference.moves
#print axioms SupportDifference.pureMoves
