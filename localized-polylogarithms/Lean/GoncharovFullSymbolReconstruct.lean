import GoncharovFullSymbolMaps
import GoncharovFullDescent

/-!
# Recovering the full rational cut from its components

On weight two the alternating exterior coordinate recovers the entire
cut. In higher weights there is no summand with two logarithms. The
truncated cut and the mixed component then recover the full cut. On
truncated primitives only the mixed component survives.
-/
noncomputable section
open scoped TensorProduct Classical
open Finset TensorProduct
namespace GoncharovCut.Presentation.Full
set_option maxHeartbeats 4400000
set_option synthInstance.maxHeartbeats 370000
set_option synthInstance.maxSize 670
set_option maxRecDepth 3600

variable {F : Type} [Field F] (W : Submodule ℚ (Free F))

private def skew (D : Type) [AddCommGroup D] [Module ℚ D] :
    D [⋀^Fin 2]→ₗ[ℚ] (D ⊗[ℚ] D) where
  toFun v := v 0 ⊗ₜ[ℚ] v 1 - v 1 ⊗ₜ[ℚ] v 0
  map_update_add' := by
    intro _ v i x y
    fin_cases i <;> simp [Function.update, add_tmul, tmul_add] <;> abel
  map_update_smul' := by
    intro _ v i c x
    fin_cases i <;> simp [Function.update, tmul_smul, smul_tmul', smul_sub]
  map_eq_zero_of_eq' := by
    intro v i j h hij
    have he : v 0 = v 1 := by
      fin_cases i <;> fin_cases j <;> first | contradiction | exact h | exact h.symm
    rw [he,sub_self]

def restoreBase : (⋀[ℚ]^2 (G F)) →ₗ[ℚ] Square W :=
  -(TensorProduct.map (LinearMap.inr ℚ (Space W) (G F)) (LinearMap.inr ℚ (Space W) (G F))).comp
    (exteriorPower.alternatingMapLinearEquiv (skew (G F)))

theorem restoreBase_wedge (p q : G F) :
    restoreBase W (baseProject W (wedge (0,p) (0,q))) = wedge (0,p) (0,q) := by
  have he := baseProject_neg_wedge W p q
  rw [map_neg,neg_eq_iff_eq_neg] at he
  rw [he,map_neg,restoreBase,LinearMap.neg_apply,neg_neg,LinearMap.comp_apply,
    exteriorPower.alternatingMapLinearEquiv_apply_ιMulti]
  change TensorProduct.map _ _ (wedge p q) = _
  rw [wedge,map_sub,TensorProduct.map_tmul,TensorProduct.map_tmul]
  rfl

def restoreMixed : Space W ⊗[ℚ] G F →ₗ[ℚ] Square W :=
  (LinearMap.id - (TensorProduct.comm ℚ (V W) (V W)).toLinearMap).comp
    (TensorProduct.map (LinearMap.inl ℚ _ _) (LinearMap.inr ℚ _ _))

def restoreTop : Space W ⊗[ℚ] Space W →ₗ[ℚ] Square W :=
  TensorProduct.map (LinearMap.inl ℚ _ _) (LinearMap.inl ℚ _ _)

theorem restoreMixed_tmul (x : Space W) (p : G F) :
    restoreMixed W (x ⊗ₜ[ℚ] p) = wedge (x,0) (0,p) := rfl

theorem restoreTop_wedge (x y : Space W) :
    restoreTop W (wedge x y) = wedge (x,0) (y,0) := by
  rw [restoreTop,wedge,map_sub,TensorProduct.map_tmul,TensorProduct.map_tmul]
  rfl

theorem restore_wedge (x y : Space W) (p q : G F) (h : p = 0 ∨ q = 0) :
    restoreTop W (wedge x y) + restoreMixed W (mixed W (wedge (x,p) (y,q))) =
      wedge (x,p) (y,q) := by
  rw [restoreTop_wedge]
  have hm : mixed W (wedge (x,p) (y,q)) = x ⊗ₜ[ℚ] q - y ⊗ₜ[ℚ] p := by
    rw [mixed,wedge,map_sub,TensorProduct.map_tmul,TensorProduct.map_tmul]
    rfl
  rw [hm,map_sub,restoreMixed_tmul,restoreMixed_tmul]
  rcases h with rfl|rfl
  · have he : ((y,q) : V W) = (y,0) + (0,q) := by simp
    rw [he]
    simp only [wedge,show ((0,0) : V W) = 0 from rfl,zero_tmul,tmul_zero,add_tmul,tmul_add]
    abel
  · have he : ((x,p) : V W) = (x,0) + (0,p) := by simp
    rw [he]
    simp only [wedge,show ((0,0) : V W) = 0 from rfl,zero_tmul,tmul_zero,add_tmul,tmul_add]
    abel

variable (ha : Arel F ≤ W) (hc : Presentation.Compatible W)
  (d₁ : Space W →ₗ[ℚ] Square W) (hd : ∀ L, d₁ (cor W L) = cut W L)

include ha in
theorem restore_cut (L : List F) (h : 4 ≤ L.length) :
    restoreTop W (Presentation.cut W L) + restoreMixed W (mixed W (cut W L)) = cut W L := by
  rw [← project_cut W ha]
  simp only [cut_eq,map_sum,← sum_add_distrib]
  refine sum_congr rfl fun j _ => sum_congr rfl fun a hₐ => ?_
  obtain ⟨h₁,h₂⟩ := mem_Icc.mp hₐ
  have hz : line (first L j a) = 0 ∨ line (second L j a) = 0 := by
    by_cases he : a = 1
    · right
      apply line_ne
      rw [second,List.length_append,List.length_take,List.length_drop,List.length_rotate]
      omega
    · left
      apply line_ne
      rw [first,List.length_take,List.length_rotate]
      omega
  have hm : TensorProduct.map (LinearMap.fst ℚ (Space W) (G F)) (LinearMap.fst ℚ (Space W) (G F))
      (wedge (fullCor W (first L j a)) (fullCor W (second L j a))) =
      wedge (cor W (first L j a)) (cor W (second L j a)) := by
    rw [wedge,map_sub,TensorProduct.map_tmul,TensorProduct.map_tmul]
    rfl
  rw [hm]
  exact restore_wedge W _ _ _ _ hz

include hd

theorem reconstruct_base (x : (truncated W ha hc).K 2) :
    restoreBase W (baseMap W ha hc d₁ x) = d₁ x.val := by
  have hs : (truncated W ha hc).weights 2 ≤ LinearMap.ker
      ((restoreBase W).comp ((baseProject W).comp d₁) - d₁) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨e,L,hL,rfl⟩
    apply LinearMap.mem_ker.mpr
    change restoreBase W (baseProject W (d₁ (cor W (readList e L)))) -
      d₁ (cor W (readList e L)) = 0
    rw [hd]
    have he : (readList e L).length = 3 := by rw [readList,List.length_map,hL]
    generalize readList e L = M at *
    match M with
    | [a,b,c] =>
      rw [triangle W ha,fullCor_pair W ha,fullCor_pair W ha,fullCor_pair W ha]
      simp only [map_add,restoreBase_wedge,sub_self]
    | [] | [_] | [_,_] | _::_::_::_::_ => simp at he
  exact sub_eq_zero.mp (LinearMap.mem_ker.mp (hs x.property.1))

theorem baseMap_zero_iff (x : (truncated W ha hc).K 2) :
    baseMap W ha hc d₁ x = 0 ↔ d₁ x.val = 0 := by
  constructor
  · intro h
    rw [← reconstruct_base W ha hc d₁ hd x,h,map_zero]
  · intro h
    change baseProject W (d₁ x.val) = 0
    rw [h,map_zero]

theorem reconstruct_mixed (m : ℕ) (x : (truncated W ha hc).K (m+1+2)) :
    restoreMixed W (mixed W (d₁ x.val)) = d₁ x.val := by
  have hs : (truncated W ha hc).weights (m+1+2) ≤ LinearMap.ker
      ((restoreTop W).comp (truncated W ha hc).d +
        (restoreMixed W).comp ((mixed W).comp d₁) - d₁) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨e,L,hL,rfl⟩
    apply LinearMap.mem_ker.mpr
    change restoreTop W (Presentation.descend W hc (cor W (readList e L))) +
      restoreMixed W (mixed W (d₁ (cor W (readList e L)))) - d₁ (cor W (readList e L)) = 0
    rw [Presentation.descend_cor,hd,restore_cut W ha _ (by rw [readList,List.length_map,hL]; omega),sub_self]
  have he := LinearMap.mem_ker.mp (hs x.property.1)
  rw [LinearMap.sub_apply,LinearMap.add_apply,LinearMap.comp_apply,
    LinearMap.mem_ker.mp x.property.2,map_zero,zero_add,sub_eq_zero] at he
  exact he

theorem mixed_zero_iff (m : ℕ) (x : (truncated W ha hc).K (m+1+2)) :
    mixed W (d₁ x.val) = 0 ↔ d₁ x.val = 0 :=
  ⟨fun h => by rw [← reconstruct_mixed W ha hc d₁ hd m x,h,map_zero],
   fun h => by rw [h,map_zero]⟩

omit hd in
theorem stepMap_value (m : ℕ) (x : (truncated W ha hc).K (m+1+2))
    (hm : mixed W (d₁ x.val) ∈ LinearMap.range
      (((truncated W ha hc).K (m+2)).subtype.rTensor (G F))) :
    ((truncated W ha hc).K (m+2)).subtype.rTensor (G F) (stepMap W ha hc d₁ m x) =
      mixed W (d₁ x.val) := by
  let B := truncated W ha hc
  have hf : (projectK B m).comp (B.K (m+2)).subtype = LinearMap.id :=
    LinearMap.ext (projectK_fix B m)
  change (B.K (m+2)).subtype.rTensor (G F)
    ((projectK B m).rTensor (G F) (mixed W (d₁ x.val))) = _
  obtain ⟨y,hy⟩ := hm
  rw [← hy]
  apply congrArg ((B.K (m+2)).subtype.rTensor (G F))
  rw [← LinearMap.rTensor_comp_apply,hf,LinearMap.rTensor_id_apply]

theorem stepMap_zero_iff (m : ℕ) (x : (truncated W ha hc).K (m+1+2))
    (hm : mixed W (d₁ x.val) ∈ LinearMap.range
      (((truncated W ha hc).K (m+2)).subtype.rTensor (G F))) :
    stepMap W ha hc d₁ m x = 0 ↔ d₁ x.val = 0 := by
  rw [← mixed_zero_iff W ha hc d₁ hd m x]
  constructor
  · intro h
    rw [← stepMap_value W ha hc d₁ m x hm,h,map_zero]
  · intro h
    change (projectK (truncated W ha hc) m).rTensor (G F) (mixed W (d₁ x.val)) = 0
    rw [h,map_zero]

end GoncharovCut.Presentation.Full
#print axioms GoncharovCut.Presentation.Full.baseMap_zero_iff
#print axioms GoncharovCut.Presentation.Full.mixed_zero_iff
#print axioms GoncharovCut.Presentation.Full.stepMap_zero_iff
