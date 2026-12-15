import SupportAffine
import ZagierMixed

/-!
# Separating the one-label summands on a frozen slice

Each surviving term has either one active label or none. The constant
is extracted once, and the increments of individual labels are
normalized to zero at the origin.
-/
noncomputable section
open Finset Filter Metric
open scoped Topology Classical ContDiff
namespace SupportRow
set_option maxHeartbeats 3200000

variable {I C E : Type} [Fintype I] [Fintype C] [DecidableEq C]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  {V : I → Type} [∀ i, Fintype (V i)] (p : ∀ i, V i → C)
  (g : ∀ i, (V i → E) → ℝ) {r : ℝ} (hr : 0 < r)
  (hd : ∀ i, ContDiffOn ℝ ∞ (g i) (ball 0 r))
  (hs : ∀ i, ∀ a b : V i, p i a = p i b)

def row (x : C → E) := ∑ i, g i (x ∘ p i)
def part (l : C) (a : E) := row p g (Pi.single l a) - row p g 0

omit [Fintype C] [NormedSpace ℝ E] [∀ i, Fintype (V i)] in
theorem part_zero (l : C) : part p g l 0 = 0 := by simp [part]

include hd hr in
omit [Fintype C] in
theorem part_diff (l : C) : DifferentiableAt ℝ (part p g l) 0 := by
  refine DifferentiableAt.sub ?_ (differentiableAt_const _)
  unfold row
  apply DifferentiableAt.fun_sum
  intro i _
  let q : E → (V i → E) := fun a => Pi.single l a ∘ p i
  have hq : DifferentiableAt ℝ q 0 := by
    apply differentiableAt_pi.mpr
    intro a
    exact ((ContinuousLinearMap.proj (R := ℝ) (φ:=fun _ : C => E) (p i a)).comp
      (ContinuousLinearMap.single ℝ (fun _ : C => E) l)).differentiableAt
  have hm : q 0 ∈ ball (0 : V i → E) r := by
    have he : q 0 = 0 := by funext a; simp [q]
    rw [he]; exact mem_ball_self hr
  exact (((hd i).contDiffAt (isOpen_ball.mem_nhds hm)).differentiableAt
    (by simp)).comp 0 hq

include hs in
omit [Fintype I] [NormedSpace ℝ E] [∀ i, Fintype (V i)] in
theorem one (x : C → E) (i : I) :
    (∑ l : C, (g i (Pi.single l (x l) ∘ p i) - g i 0)) = g i (x ∘ p i) - g i 0 := by
  by_cases hv : Nonempty (V i)
  · obtain ⟨a⟩ := hv
    rw [sum_eq_single (p i a)]
    · have he : (Pi.single (p i a) (x (p i a)) ∘ p i) = x ∘ p i := by
        funext b
        simp only [Function.comp_apply,Pi.single_apply,hs i b a,ite_true]
      rw [he]
    · intro l _ hl
      have he : (Pi.single l (x l) ∘ p i) = 0 := by
        funext b
        simp [hs i b a,Ne.symm hl]
      rw [he,sub_self]
    · simp
  · have he (y : C → E) : y ∘ p i = 0 := funext fun a => False.elim (hv ⟨a⟩)
    simp [he]

include hs in
omit [NormedSpace ℝ E] [∀ i, Fintype (V i)] in
theorem expansion (x : C → E) :
    row p g x = row p g 0 + ∑ l, part p g l (x l) := by
  rw [← sub_eq_iff_eq_add']
  simp only [part,row,← Finset.sum_sub_distrib,show ∀ i, ((0 : C → E) ∘ p i) = 0 from fun _ => rfl]
  rw [sum_comm (s := (univ : Finset C))]
  exact sum_congr rfl fun i _ => (one p g hs x i).symm

open SliceMollify FiniteANOVA

theorem singleton_active {k m : ℕ} (e : Fin k ↪ Fin m) (s : Finset (Fin m))
    (hl : fixedSet e ⊆ s) (hn : s.card ≤ (fixedSet e).card + 1) (a b : Active e s) :
    e a.val = e b.val := by
  have h : (s \ fixedSet e).card ≤ 1 := by rw [card_sdiff_of_subset hl]; omega
  exact card_le_one.mp h _ (mem_sdiff.mpr ⟨a.property,free_not_fixed e _⟩) _
    (mem_sdiff.mpr ⟨b.property,free_not_fixed e _⟩)

end SupportRow
#print axioms SupportRow.expansion
#print axioms SupportRow.part_diff
#print axioms SupportRow.singleton_active
