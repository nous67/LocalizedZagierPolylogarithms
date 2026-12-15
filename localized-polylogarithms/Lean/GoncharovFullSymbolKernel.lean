import GoncharovFullSymbolReconstruct
import GoncharovFullMixed

/-!
# Full primitive kernels in the rational period comparison

The mixed tensor already lies in the subspace used for the projected
step. Consequently the projection loses no information on any truncated
primitive, and the comparison determinants concern precisely the kernel
of the full cut on each such subspace.
-/
noncomputable section
open scoped TensorProduct Classical
open GoncharovPeriod Finset
namespace GoncharovCut.Presentation.Full
set_option maxHeartbeats 4600000
set_option synthInstance.maxHeartbeats 360000
set_option synthInstance.maxSize 670
set_option maxRecDepth 3600

variable {F : Type} [Field F] (W : Submodule ℚ (Free F))
  (ha : Arel F ≤ W) (hc : Presentation.Compatible W)
  (d₁ : Space W →ₗ[ℚ] Square W) (hd : ∀ L, d₁ (cor W L) = cut W L)

/-- A logarithm has weight one, so the complementary word has the preceding weight. -/
theorem mixed_cut_weight (m : ℕ) (L : List F) (hl : L.length = m+4) :
    mixed W (cut W L) ∈ LinearMap.range
      (((truncated W ha hc).weights (m+2)).subtype.rTensor (G F)) := by
  let B := truncated W ha hc
  let R := LinearMap.range ((B.weights (m+2)).subtype.rTensor (G F))
  have h (U V : List F) (he : U.length+V.length = m+5) : cor W U ⊗ₜ[ℚ] line V ∈ R := by
    by_cases hv : V.length = 2
    · have hu : cor W U ∈ B.weights (m+2) := B.cor_mem_weights (by omega)
      exact ⟨(⟨cor W U,hu⟩ : B.weights (m+2)) ⊗ₜ[ℚ] line V,rfl⟩
    · rw [line_ne V hv,TensorProduct.tmul_zero]
      exact R.zero_mem
  rw [cut_eq,map_sum]
  refine R.sum_mem fun j _ => ?_
  rw [map_sum]
  refine R.sum_mem fun a hₐ => ?_
  obtain ⟨h₁,h₂⟩ := mem_Icc.mp hₐ
  have he : (first L j a).length+(second L j a).length = m+5 := by
    rw [first,second,List.length_append,List.length_take,List.length_take,List.length_drop,
      List.length_rotate]
    omega
  rw [mixed,wedge,map_sub,TensorProduct.map_tmul,TensorProduct.map_tmul]
  exact R.sub_mem (h _ _ he) (h _ _ ((Nat.add_comm _ _).trans he))

include hd in
theorem mixed_weight (m : ℕ) (x : (truncated W ha hc).K (m+1+2)) :
    mixed W (d₁ x.val) ∈ LinearMap.range
      (((truncated W ha hc).weights (m+2)).subtype.rTensor (G F)) := by
  have h : (truncated W ha hc).weights (m+1+2) ≤
      (LinearMap.range (((truncated W ha hc).weights (m+2)).subtype.rTensor (G F))).comap
        ((mixed W).comp d₁) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨e,L,hL,rfl⟩
    change mixed W (d₁ (cor W (readList e L))) ∈ LinearMap.range
      (((truncated W ha hc).weights (m+2)).subtype.rTensor (G F))
    rw [hd]
    exact mixed_cut_weight W ha hc m _ (by rw [readList,List.length_map,hL])
  exact h x.property.1

include hd

theorem stepMap_mixed (m : ℕ) (x : (truncated W ha hc).K (m+1+2)) :
    ((truncated W ha hc).K (m+2)).subtype.rTensor (G F) (stepMap W ha hc d₁ m x) =
      mixed W (d₁ x.val) :=
  stepMap_value W ha hc d₁ m x
    (mixed_mem W ha hc d₁ hd m x (mixed_weight W ha hc d₁ hd m x))

theorem baseMap_kernel :
    LinearMap.ker (baseMap W ha hc d₁) =
      LinearMap.ker (d₁.comp ((truncated W ha hc).K 2).subtype) := by
  ext x
  rw [LinearMap.mem_ker,LinearMap.mem_ker]
  exact baseMap_zero_iff W ha hc d₁ hd x

theorem stepMap_kernel (m : ℕ) :
    LinearMap.ker (stepMap W ha hc d₁ m) =
      LinearMap.ker (d₁.comp ((truncated W ha hc).K (m+1+2)).subtype) := by
  ext x
  rw [LinearMap.mem_ker,LinearMap.mem_ker]
  exact stepMap_zero_iff W ha hc d₁ hd m x
    (mixed_mem W ha hc d₁ hd m x (mixed_weight W ha hc d₁ hd m x))

/-- On the weight space, a vector killed by the full cut is already a
truncated primitive. This states the equality directly in the ambient space. -/
theorem full_primitive (m : ℕ) :
    (truncated W ha hc).K (m+2) ⊓ LinearMap.ker d₁ =
      (truncated W ha hc).weights (m+2) ⊓ LinearMap.ker d₁ := by
  have hh : (truncated W ha hc).d =
      (TensorProduct.map (LinearMap.fst ℚ (Space W) (G F)) (LinearMap.fst ℚ (Space W) (G F))).comp d₁ := by
    apply quotient_ext W
    intro L
    rw [LinearMap.comp_apply,hd,project_cut W ha]
    exact Presentation.descend_cor W hc L
  apply le_antisymm (inf_le_inf_right _ inf_le_left)
  rintro x ⟨hx,hz⟩
  refine ⟨⟨hx,LinearMap.mem_ker.mpr ?_⟩,hz⟩
  rw [hh,LinearMap.comp_apply,LinearMap.mem_ker.mp hz,map_zero]

variable [NumberField F] (p : ∀ m : ℕ, ↥((truncated W ha hc).K (m+2)) →ₗ[ℚ]
    (PeriodCriterion.Place F (m+2) → ℝ)) (i : ℕ)

theorem rationalData_determinants_iff :
    (rationalData W ha hc d₁ p).Determinants i ↔
      ∀ m, m ≤ i → Det (d₁.comp ((truncated W ha hc).K (m+2)).subtype) (p m) := by
  have h₀ : Det (baseMap W ha hc d₁) (p 0) ↔
      Det (d₁.comp ((truncated W ha hc).K 2).subtype) (p 0) := by
    unfold Det
    rw [baseMap_kernel W ha hc d₁ hd]
  have hs (m : ℕ) : Det (stepMap W ha hc d₁ m) (p (m+1)) ↔
      Det (d₁.comp ((truncated W ha hc).K (m+1+2)).subtype) (p (m+1)) := by
    unfold Det
    rw [stepMap_kernel W ha hc d₁ hd m]
  constructor
  · intro h m hm
    cases m with
    | zero => exact h₀.mp h.bottom
    | succ m => exact (hs m).mp (h.next m (by omega))
  · intro h
    exact ⟨h₀.mpr (h 0 (Nat.zero_le _)),fun m hm => (hs m).mpr (h (m+1) hm)⟩

end GoncharovCut.Presentation.Full
#print axioms GoncharovCut.Presentation.Full.stepMap_mixed
#print axioms GoncharovCut.Presentation.Full.baseMap_kernel
#print axioms GoncharovCut.Presentation.Full.stepMap_kernel
#print axioms GoncharovCut.Presentation.Full.full_primitive
#print axioms GoncharovCut.Presentation.Full.rationalData_determinants_iff
