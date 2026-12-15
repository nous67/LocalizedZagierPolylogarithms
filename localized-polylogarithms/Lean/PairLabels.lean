import PairConditionSamples
import PairedOne

/-!
# Free pairs in the head-and-tail enumeration

A split is any enumeration of both copies of the pair index. Transporting
the injective frame along it gives exactly the original two labels at the
corresponding slots. This argument does not require an ordering of the pairs.
-/
noncomputable section
open Finset PairedOne
open scoped Classical
namespace PairLabels
variable {ι C : Type*} {k : ℕ}

def split [Fintype ι] (h : 2 * Fintype.card ι = k + 1) :
    ι ⊕ ι ≃ Option (Fin k) :=
  Fintype.equivOfCardEq (by rw [Fintype.card_sum,Fintype.card_option,Fintype.card_fin,← two_mul,h])

variable (q : PairCondition.Frame ι C) (s : ι ⊕ ι ≃ Option (Fin k))

def labels : Labels C k where
  head := Sum.elim q.left q.right (s.symm none)
  tail j := Sum.elim q.left q.right (s.symm (some j))

theorem slot (a : Option (Fin k)) :
    BlockIntegral.label (labels q s).head (labels q s).tail a =
      Sum.elim q.left q.right (s.symm a) := by
  cases a <;> rfl

theorem left (i : ι) :
    q.left i = BlockIntegral.label (labels q s).head (labels q s).tail (s (.inl i)) := by
  rw [slot,Equiv.symm_apply_apply]
  rfl

theorem right (i : ι) :
    q.right i = BlockIntegral.label (labels q s).head (labels q s).tail (s (.inr i)) := by
  rw [slot,Equiv.symm_apply_apply]
  rfl

theorem matches_frame : q.Matches s (labels q s) :=
  ⟨left q s,right q s⟩

theorem injective : Function.Injective (BlockIntegral.label (labels q s).head (labels q s).tail) := by
  intro a b hab
  rw [slot,slot] at hab
  apply s.symm.injective
  cases ha : s.symm a with
  | inl i =>
    cases hb : s.symm b with
    | inl j =>
      rw [ha,hb,Sum.elim_inl,Sum.elim_inl] at hab
      exact congrArg Sum.inl (q.left.injective hab)
    | inr j =>
      rw [ha,hb] at hab
      exact (q.apart i j hab).elim
  | inr i =>
    cases hb : s.symm b with
    | inl j =>
      rw [ha,hb] at hab
      exact (q.apart j i hab.symm).elim
    | inr j =>
      rw [ha,hb,Sum.elim_inr,Sum.elim_inr] at hab
      exact congrArg Sum.inr (q.right.injective hab)

variable [Fintype ι]

theorem mem (a : Option (Fin k)) :
    BlockIntegral.label (labels q s).head (labels q s).tail a ∈ q.labels univ := by
  rw [slot]
  cases s.symm a with
  | inl i => exact mem_union_left _ (mem_map.mpr ⟨i,mem_univ i,rfl⟩)
  | inr i => exact mem_union_right _ (mem_map.mpr ⟨i,mem_univ i,rfl⟩)

theorem image : univ.image (BlockIntegral.label (labels q s).head (labels q s).tail) =
    q.labels univ := by
  apply Finset.Subset.antisymm
  · exact Finset.image_subset_iff.mpr fun a _ => mem q s a
  · intro c hc
    rcases mem_union.mp hc with h|h
    · obtain ⟨i,_,rfl⟩ := mem_map.mp h
      exact mem_image.mpr ⟨s (.inl i),mem_univ _,(left q s i).symm⟩
    · obtain ⟨i,_,rfl⟩ := mem_map.mp h
      exact mem_image.mpr ⟨s (.inr i),mem_univ _,(right q s i).symm⟩

theorem avoids {T : Finset C} (h : Disjoint T (q.labels univ)) :
    (labels q s).avoids T := by
  have hi (a : Option (Fin k)) :
      BlockIntegral.label (labels q s).head (labels q s).tail a ∉ T :=
    fun ha => Finset.disjoint_left.mp h ha (mem q s a)
  exact ⟨hi none, fun i => hi (some i)⟩

end PairLabels
#print axioms PairLabels.slot
#print axioms PairLabels.left
#print axioms PairLabels.right
#print axioms PairLabels.matches_frame
#print axioms PairLabels.injective
#print axioms PairLabels.mem
#print axioms PairLabels.image
#print axioms PairLabels.avoids
