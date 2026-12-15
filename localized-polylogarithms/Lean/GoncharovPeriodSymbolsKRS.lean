import GoncharovTensorCorrectionKRS

/-!
# The corrected period depends only on its weight and the chosen embedding

Every place in the target weight occurs once in each strictly lower
weight of the same parity. We evaluate the corresponding sum over slots,
including the case of real embeddings where the odd weights alone occur.
-/
noncomputable section
open NumberField Finset PeriodCriterion GoncharovTensor
open scoped Classical
namespace GoncharovPeriod
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 290000

def normalized (n : ℕ) (z : ℂ) : ℝ :=
  zagier n z +
    ∑ j ∈ range (n-2), if Even (n-(j+2)) then
      zagier (j+2) z * (krsFactor n (n-(j+2)) * Real.log ‖z‖ ^ (n-(j+2))) else 0

variable (F : Type) [Field F] [NumberField F] (i : ℕ) (x : F)

private theorem lower_place_sum (n : ℕ) (σ : InfinitePlace F) (hσ : Even n → σ.IsComplex)
    (j : Fin i) :
    (∑ τ : Place F (j.val+2),
      if some τ.val = some σ ∧ j.val+2 < n ∧ Even (n-(j.val+2)) then
        period F (j.val+2) τ x *
          (krsFactor n (n-(j.val+2)) * Real.log ‖σ.embedding x‖ ^ (n-(j.val+2))) else 0) =
      if j.val+2 < n ∧ Even (n-(j.val+2)) then
        zagier (j.val+2) (σ.embedding x) *
          (krsFactor n (n-(j.val+2)) * Real.log ‖σ.embedding x‖ ^ (n-(j.val+2))) else 0 := by
  by_cases h : j.val+2 < n ∧ Even (n-(j.val+2))
  · have hp : Even (j.val+2) → σ.IsComplex := by
      intro he
      apply hσ
      exact Nat.sub_add_cancel h.1.le ▸ h.2.add he
    let τ : Place F (j.val+2) := ⟨σ,hp⟩
    rw [if_pos h, sum_eq_single_of_mem τ (mem_univ _)]
    · rw [if_pos ⟨rfl,h⟩]
      rfl
    · intro ρ _ hne
      apply if_neg
      exact fun e => hne (Subtype.ext (Option.some.inj e.1))
  · simp only [h,and_false,if_false,sum_const_zero]

private theorem lower_sum (n : ℕ) (hn : n ≤ i+2)
    (σ : InfinitePlace F) (hσ : Even n → σ.IsComplex) :
    (∑ j : PeriodCriterion.Index F i,
      if testPlace F i j = some σ ∧ weight F i j < n ∧ Even (n - weight F i j) then
        tests F i id x j * (krsFactor n (n-weight F i j) *
          Real.log ‖σ.embedding x‖ ^ (n-weight F i j)) else 0) =
    ∑ j ∈ range (n-2), if Even (n-(j+2)) then
      zagier (j+2) (σ.embedding x) *
        (krsFactor n (n-(j+2)) * Real.log ‖σ.embedding x‖ ^ (n-(j+2))) else 0 := by
  let g (j : ℕ) := if Even (n-(j+2)) then
      zagier (j+2) (σ.embedding x) *
        (krsFactor n (n-(j+2)) * Real.log ‖σ.embedding x‖ ^ (n-(j+2))) else 0
  rw [Fintype.sum_sum_type,Fintype.sum_option,Fintype.sum_sigma]
  simp only [testPlace,weight,tests,Sum.elim_inl,Sum.elim_inr,coefficient,id_eq,
    reduceCtorEq,false_and,not_lt.mpr hn,and_false,if_false,sum_const_zero,zero_add,add_zero]
  refine Eq.trans (b := ∑ j : Fin i, if j.val+2 < n then g j.val else 0) ?_ ?_
  · refine sum_congr rfl fun j _ => ?_
    rw [lower_place_sum F i x n σ hσ j]
    simp only [g,ite_and]
  · rw [Fin.sum_univ_eq_sum_range (fun j => if j+2 < n then g j else 0),← sum_filter]
    have hf : (range i).filter (fun j => j+2 < n) = range (n-2) := by
      ext j
      simp only [mem_filter,mem_range]
      omega
    rw [hf]

theorem lower_period_normalized (k : PeriodCriterion.Index F i) (σ : InfinitePlace F)
    (hσ : testPlace F i k = some σ) :
    lowerPeriod F i x k σ = normalized (weight F i k) (σ.embedding x) := by
  have hp : Even (weight F i k) → σ.IsComplex := by
    rcases k with (_|⟨m,τ⟩)|τ
    · cases hσ
    · exact (Option.some.inj hσ : τ.val = σ) ▸ τ.property
    · exact (Option.some.inj hσ : τ.val = σ) ▸ τ.property
  have hn : weight F i k ≤ i+2 := by
    rcases k with (_|⟨m,τ⟩)|τ <;> simp only [weight] <;> omega
  rw [lowerPeriod,normalized,lower_sum F i x _ hn σ hp]
  congr 1
  rcases k with (_|⟨m,τ⟩)|τ
  · cases hσ
  · rw [← (Option.some.inj hσ : τ.val = σ)]
    rfl
  · rw [← (Option.some.inj hσ : τ.val = σ)]
    rfl

end GoncharovPeriod
#print axioms GoncharovPeriod.lower_period_normalized
