import SupportFree
import SupportElimination

/-!
# Stability of the arithmetic slice under equal free block totals

Frozen labels cancel in the difference of two full sums. The remaining
part is the inverse coordinate map applied to the difference of the
free sums. Exponentiating the three equalities preserves both the
midpoint equation and the period arguments.
-/
noncomputable section
open NumberField DirectBox Finset ZagierComparison DirectLabels.Groups SlicePools
open SlicePeriods (flatten)
open scoped Classical
namespace SupportFree
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 310000
set_option synthInstance.maxSize 420
set_option maxRecDepth 4200

variable (F : Type) [Field F] [NumberField F] (i : ℕ) {k : ℕ}
    (e : Fin k ↪ Labels i) (u : Labels i → Coord F) {η : ℝ} (hη : 0 < η)

theorem extend_sum (x y : X F k) (A : Finset (Labels i))
    (h : (∑ l ∈ univ.filter (fun l => e l ∈ A), y l) =
      ∑ l ∈ univ.filter (fun l => e l ∈ A), x l) :
    (∑ j ∈ A, extend F i e u y j) = ∑ j ∈ A, extend F i e u x j := by
  let S := univ.filter (fun l => e l ∈ A)
  have hs : S.map e ⊆ A := by
    intro j hj
    obtain ⟨l,hl,rfl⟩ := mem_map.mp hj
    exact (mem_filter.mp hl).2
  rw [← sub_eq_zero,← sum_sub_distrib,← sum_subset hs]
  · rw [sum_map]
    simp only [extend_at,sum_sub_distrib,← map_sum,S,h,sub_self]
  · intro j hj hne
    rcases SliceTranslate.split_index e j with hf|⟨l,rfl⟩
    · rw [extend_fixed _ _ _ _ _ _ hf,extend_fixed _ _ _ _ _ _ hf,sub_self]
    · exact (hne (mem_map.mpr ⟨l,mem_filter.mpr ⟨mem_univ _,hj⟩,rfl⟩)).elim

theorem stable : SupportElimination.Stable (G i) e (w F i e u hη) (ok F i e u) := by
  intro x hx y he
  have hs (a : Labels i) := extend_sum F i e u x y (block (G i) a) (he a)
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < (G i).a.card by rw [(G i).ca]; unfold length; omega)
  obtain ⟨b,hb⟩ := card_pos.mp (show 0 < (G i).b.card by rw [(G i).cb]; unfold length; omega)
  obtain ⟨c,hc⟩ := card_pos.mp (show 0 < (G i).c.card by rw [(G i).cc]; unfold length; omega)
  have h₁ := hs a
  have h₂ := hs b
  have h₃ := hs c
  rw [block_a _ ha] at h₁
  rw [block_b _ hb] at h₂
  rw [block_c _ hc] at h₃
  constructor
  · unfold ok fullEquation expAll at hx ⊢
    rw [← DirectBox.exp_sum,← DirectBox.exp_sum,← DirectBox.exp_sum,h₁,h₂,h₃]
    rw [← DirectBox.exp_sum,← DirectBox.exp_sum,← DirectBox.exp_sum] at hx
    exact hx
  · funext j
    unfold w
    apply congrArg (PeriodCriterion.archTest hη F i j)
    funext v
    simp only [ratio,place_prod_logs,h₁,h₃]

end SupportFree
#print axioms SupportFree.extend_sum
#print axioms SupportFree.stable
