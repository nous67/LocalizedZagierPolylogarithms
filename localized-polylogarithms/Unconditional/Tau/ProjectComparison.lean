import ProjectDefs
import LocalizedTwo

/-!
# Identification with the project's periods and integral boundary

We compare the full Bernoulli sum on the closed disc in every weight.
At norm one the possibly divergent weight-one series has zero coefficient.
In weight two inversion gives the identification on the entire complex plane.
-/
noncomputable section
namespace ZagierBridge.Compare
open TauCeti.Polylog NumberField Eisenstein Bloch
open scoped Classical TensorProduct
set_option maxHeartbeats 2500000
set_option maxRecDepth 4000

theorem series {n : ℕ} {z : ℂ} (hn : 2 ≤ n) (hz : ‖z‖ ≤ 1) :
    PeriodCriterion.polylog n z = polylog n z := by
  simpa [PeriodCriterion.polylog,PeriodCriterion.term] using
    (hasSum_polylog_of_norm_le_one (n := n) (by omega) hz).tsum_eq

theorem closed {n : ℕ} {z : ℂ} (hn : 2 ≤ n) (hz : ‖z‖ ≤ 1) :
    PeriodCriterion.zagier n z = corrected n z := by
  unfold PeriodCriterion.zagier PeriodCriterion.component corrected
  have eq : ∀ j ∈ Finset.range n, (PeriodCriterion.correction j z : ℂ) *
      PeriodCriterion.polylog (n - j) z =
      ((2 ^ j * (bernoulli j : ℝ) / (j.factorial : ℝ) * Real.log ‖z‖ ^ j : ℝ) : ℂ) *
      polylog (↑(n-j) : ℤ) z := by
    intro j hj
    rw [PeriodCriterion.correction,Polynomial.bernoulli_eval_zero]
    by_cases h : 2 ≤ n - j
    · rw [series h hz]
    have hj' := Finset.mem_range.mp hj
    have he : n - j = 1 := by omega
    rw [he]
    rcases hz.eq_or_lt with hz | hz
    · simp [hz,zero_pow (by omega : j ≠ 0)]
    · have e : PeriodCriterion.polylog 1 z = polylog 1 z := by
        simpa [PeriodCriterion.polylog,PeriodCriterion.term] using (hasSum_polylog_one hz).tsum_eq
      rw [e,Nat.cast_one]
  rw [Finset.sum_congr rfl eq]

theorem global_two (z : ℂ) : ZagierIntegral.globalPeriod 2 z = blochWigner z := by
  rw [ZagierIntegral.globalPeriod]
  split
  · rename_i h
    rw [closed le_rfl h,corrected_two]
  · rename_i h
    have hi : ‖z⁻¹‖ ≤ 1 := by rw [norm_inv]; exact inv_le_one_of_one_le₀ (not_le.mp h).le
    rw [closed le_rfl hi,corrected_two,blochWigner_inv]
    ring

variable {F : Type} [Field F]

theorem log_last (a : Arg F) : ZagierIntegral.logZ F a.val = last a := by
  simp [ZagierIntegral.logZ,DirectSymbol.logValue,a.property.1,last]

theorem log_first (a : Arg F) : ZagierIntegral.logZ F (1-a.val) = first a := by
  simp [ZagierIntegral.logZ,DirectSymbol.logValue,sub_ne_zero.mpr a.property.2.symm,first]

theorem boundary_two (w : FormalZ F) :
    ZagierIntegral.sumBoundary F (ZagierIntegral.globalValues F) 0 w = 0 ↔ exteriorCycle w := by
  change (Finsupp.linearCombination ℤ (fun a : Arg F => ZagierIntegral.bot F a.val)) w = 0 ↔ _
  simp only [Finsupp.linearCombination_apply,Finsupp.sum,ZagierIntegral.bot,
    log_first,log_last,exteriorCycle]

theorem boundary {w : FormalZ F} (hw : Cycle w) (i : ℕ) :
    ZagierIntegral.sumBoundary F (ZagierIntegral.globalValues F) i w = 0 := by
  cases i with
  | zero => exact (boundary_two w).mpr hw.1
  | succ i =>
    let g := fun a : Arg F => ZagierIntegral.s F (ZagierIntegral.globalValues F) i a.val
    change Finsupp.linearCombination ℤ
      (fun a : Arg F => g a ⊗ₜ[ℤ] ZagierIntegral.logZ F a.val) w = 0
    simpa only [Finsupp.linearCombination_apply,Finsupp.sum,log_last] using hw.2 _ g

theorem region_norm {η : ℝ} {x : F} (hx : region F η x) (v : InfinitePlace F) :
    ‖v.embedding x‖ < 1 := by
  have h := lt_of_lt_of_le (hx v) (min_le_right _ _)
  have e : ‖(1:ℂ)/2‖ = 1/2 := by simp
  linarith [norm_sub_norm_le (v.embedding x) ((1:ℂ)/2)]

theorem window_column {η : ℝ} (i : ℕ) (w : FormalZ F)
    (hw : ∀ a ∈ w.support, region F η a.val) :
    ZagierIntegral.classicalColumn F i w = column F (i+2) w := by
  funext v
  simp only [ZagierIntegral.classicalColumn,Finset.sum_apply,Pi.smul_apply,PeriodCriterion.periods,
    PeriodCriterion.period,column]
  exact Finset.sum_congr rfl fun a ha => by
    rw [closed (by omega) (region_norm (hw a ha) v.val).le]

theorem global_column (i : ℕ) (w : FormalZ F)
    (hw : ∀ a ∈ w.support, ∀ v : Place F (i+2), ‖v.val.embedding a.val‖ ≤ 1) :
    ZagierIntegral.sumPeriods F (ZagierIntegral.globalValues F) i w = column F (i+2) w := by
  change Finsupp.linearCombination ℤ
    (fun a : Arg F => ZagierIntegral.globalValues F i a.val) w = _
  funext v
  simp only [Finsupp.linearCombination_apply,Finsupp.sum,Finset.sum_apply,Pi.smul_apply,
    ZagierIntegral.globalValues,ZagierIntegral.globalPeriod,column]
  exact Finset.sum_congr rfl fun a ha => by
    rw [ite_eq_left (hw a ha v),closed (by omega) (hw a ha v)]

theorem global_column_two (w : FormalZ F) :
    ZagierIntegral.sumPeriods F (ZagierIntegral.globalValues F) 0 w = column F 2 w := by
  change Finsupp.linearCombination ℤ
    (fun a : Arg F => ZagierIntegral.globalValues F 0 a.val) w = _
  funext v
  simp only [Finsupp.linearCombination_apply,Finsupp.sum,Finset.sum_apply,Pi.smul_apply,
    ZagierIntegral.globalValues,zero_add,global_two,column,corrected_two]

end ZagierBridge.Compare
#print axioms ZagierBridge.Compare.closed
#print axioms ZagierBridge.Compare.global_two
#print axioms ZagierBridge.Compare.boundary
#print axioms ZagierBridge.Compare.window_column
#print axioms ZagierBridge.Compare.global_column
