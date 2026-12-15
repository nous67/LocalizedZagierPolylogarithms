import ZagierThreeBasic

/-! # Extending continuity of the real trilogarithm by inversion -/
namespace ZagierThree

theorem D_inv (x : ℝ) : D x⁻¹ = D x := by
  unfold D
  rw [Complex.ofReal_inv,ZagierIntegral.globalPeriod_inv]
  norm_num

theorem D_cont_of_unit (h : ContinuousOn D {x : ℝ | |x| ≤ 1}) : Continuous D := by
  have hv : ContinuousOn (fun x : ℝ => x⁻¹) {x : ℝ | 1 ≤ |x|} := by
    apply continuousOn_id.inv₀
    intro x hx
    exact abs_pos.mp (lt_of_lt_of_le zero_lt_one hx)
  have hu : ContinuousOn D {x : ℝ | 1 ≤ |x|} := by
    refine (h.comp' hv ?_).congr (fun x _ => (D_inv x).symm)
    intro x hx
    change |x⁻¹| ≤ 1
    rw [abs_inv]
    exact inv_le_one_of_one_le₀ hx
  have he : {x : ℝ | |x| ≤ 1} ∪ {x : ℝ | 1 ≤ |x|} = Set.univ :=
    Set.eq_univ_of_forall fun x => le_total |x| 1
  rw [← continuousOn_univ,← he]
  exact h.union_of_isClosed hu (isClosed_le continuous_abs continuous_const)
    (isClosed_le continuous_const continuous_abs)

end ZagierThree
#print axioms ZagierThree.D_inv
#print axioms ZagierThree.D_cont_of_unit
