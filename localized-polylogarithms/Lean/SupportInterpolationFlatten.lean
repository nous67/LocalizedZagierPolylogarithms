import SliceAnalyticChainCharts

/-!
# Isometric coordinates for opened logarithmic cubes

Real and imaginary slots use the sup norm before and after flattening.
The same identification on a family of labels respects balls, sums,
the label restriction maps and polynomial evaluation on pairs of indices.
-/
noncomputable section
open NumberField DirectBox Metric
open scoped Classical
namespace SlicePeriods
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 190000
variable (F : Type) [Field F] [NumberField F]

theorem flatten_norm (x : Coord F) : ‖flatten F x‖ = ‖x‖ := by
  apply le_antisymm
  · refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr ?_
    rintro (j|⟨j,_|_⟩)
    · exact (norm_le_pi_norm x.1 j).trans (norm_fst_le x)
    · exact (norm_fst_le (x.2 j)).trans ((norm_le_pi_norm x.2 j).trans (norm_snd_le x))
    · exact (norm_snd_le (x.2 j)).trans ((norm_le_pi_norm x.2 j).trans (norm_snd_le x))
  · rw [Prod.norm_def]
    refine max_le ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr ?_)
      ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr ?_)
    · exact fun j => norm_le_pi_norm (flatten F x) (.inl j)
    · intro j
      rw [Prod.norm_def]
      exact max_le (norm_le_pi_norm (flatten F x) (.inr (j,false)))
        (norm_le_pi_norm (flatten F x) (.inr (j,true)))

def flattenIso : Coord F ≃ₗᵢ[ℝ] (Axis F → ℝ) where
  toLinearEquiv := flattenLinear F
  norm_map' := flatten_norm F

variable {I : Type} [Fintype I]

def flattenAll : (I → Coord F) ≃ₗᵢ[ℝ] (I → Axis F → ℝ) where
  toLinearEquiv := LinearEquiv.piCongrRight (fun _ => flattenLinear F)
  norm_map' x := by
    change ‖fun i => flatten F (x i)‖ = ‖x‖
    apply le_antisymm
    · exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i =>
        (flatten_norm F (x i)).trans_le (norm_le_pi_norm x i)
    · exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i =>
        (flatten_norm F (x i)).symm.trans_le
          (norm_le_pi_norm (fun j => flatten F (x j)) i)

@[simp] theorem flattenAll_apply (x : I → Coord F) (i : I) :
    flattenAll F x i = flatten F (x i) := rfl

@[simp] theorem flattenAll_symm_apply (x : I → Axis F → ℝ) (i : I) :
    (flattenAll F).symm x i = (flatten F).symm (x i) := rfl

@[simp] theorem flattenAll_ball (x : I → Coord F) (r : ℝ) :
    flattenAll F x ∈ ball 0 r ↔ x ∈ ball 0 r := by
  rw [mem_ball_zero_iff,mem_ball_zero_iff,LinearIsometryEquiv.norm_map]

theorem flatten_sum (x : I → Coord F) (T : Finset I) :
    flatten F (∑ i ∈ T, x i) = ∑ i ∈ T, flattenAll F x i :=
  map_sum (flatten F) _ _

def flatLabels : (I → Coord F) →ₗ[ℝ] (I × Axis F → ℝ) where
  toFun x := Function.uncurry (flattenAll F x)
  map_add' x y := by ext ⟨i,j⟩; simp [Function.uncurry]
  map_smul' c x := by ext ⟨i,j⟩; simp [Function.uncurry]

@[simp] theorem flatLabels_apply (x : I → Coord F) (p : I × Axis F) :
    flatLabels F x p = flatten F (x p.1) p.2 := rfl

end SlicePeriods
#print axioms SlicePeriods.flatten_norm
#print axioms SlicePeriods.flattenAll
#print axioms SlicePeriods.flatLabels
