import GoncharovSpecDegree

/-!
# Testing a homogeneous full cut in the final quotient

All terms of the cut in weight n+1 have child weights at most n. The
degree projections therefore allow us to read the cut in the quotient
by the first n stages, retaining the weight-one logarithms. In particular
a primitive family of quadrilaterals has equal specializations.
-/
noncomputable section
open scoped Classical TensorProduct
open Finset
namespace GoncharovCut.Presentation.Spec
set_option maxHeartbeats 3400000
set_option synthInstance.maxHeartbeats 380000
set_option maxRecDepth 3400

variable (F : Type*) [Field F] (n : ℕ)

private def trim : Module.End ℚ (A F) :=
  ∑ j ∈ range n, project (Arel F) (homogeneous_Arel F) (j+1)

private theorem trim_mem (x : A F) (hx : x ∈ allRel F) : trim F n x ∈ R n F := by
  rw [trim,LinearMap.sum_apply]
  refine Submodule.sum_mem _ fun j hj => ?_
  apply R_mono F (show j+1 ≤ n from mem_range.mp hj)
  have he := project_degree F j hx
  rw [Submodule.mem_comap] at he
  obtain ⟨y,hy,eq⟩ := he
  rw [← eq]
  exact diff_mem hy

private def readStage : Space (W F) →ₗ[ℚ] (A F ⧸ R n F) :=
  (W F).liftQ ((R n F).mkQ.comp ((trim F n).comp (Arel F).mkQ)) (by
    intro x hx
    rw [LinearMap.mem_ker,LinearMap.comp_apply,LinearMap.comp_apply,
      Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
    exact trim_mem F n _ hx)

private theorem readStage_cor (L : List F) (hL : 2 ≤ L.length) (h : L.length ≤ n+1) :
    readStage F n (cor (W F) L) = (R n F).mkQ (cor (Arel F) L) := by
  change (R n F).mkQ (trim F n (cor (Arel F) L)) = _
  congr 1
  rw [trim,LinearMap.sum_apply,sum_eq_single_of_mem (L.length-2) (mem_range.mpr (by omega))]
  · rw [project_cor,if_pos (by omega)]
  · intro j _ hj
    rw [project_cor,if_neg (by omega)]

private def readFull := (readStage F n).prodMap (LinearMap.id : Module.End ℚ (Full.G F))

private theorem readFull_cor (L : List F) (hL : 2 ≤ L.length) (h : L.length ≤ n+1) :
    readFull F n (Full.fullCor (W F) L) = reduce (R n F) (Full.fullCor (Arel F) L) :=
  Prod.ext (readStage_cor F n L hL h) rfl

private theorem readFull_cut (L : List F) (hL : L.length = n+2) :
    cutMod (R n F) (cor (Arel F) L) =
      TensorProduct.map (readFull F n) (readFull F n) (Full.cut (W F) L) := by
  rw [cutMod,LinearMap.comp_apply,Full.d_cor,Full.cut_eq,Full.cut_eq,map_sum,map_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [map_sum,map_sum]
  refine sum_congr rfl fun a ha => ?_
  obtain ⟨h₁,h₂⟩ := mem_Icc.mp ha
  have hu := readFull_cor F n (first L j a)
    (by rw [first,List.length_take,List.length_rotate]; omega)
    (by rw [first,List.length_take,List.length_rotate]; omega)
  have hv := readFull_cor F n (second L j a)
    (by rw [second,List.length_append,List.length_take,List.length_drop,List.length_rotate]; omega)
    (by rw [second,List.length_append,List.length_take,List.length_drop,List.length_rotate]; omega)
  simp only [Full.wedge,map_sub,TensorProduct.map_tmul,hu,hv]

variable [Infinite F]

theorem prim_of_full (x : A F) (hx : x ∈ (affine F).weights (n+1))
    (hd : Full.descend (W F) (fullCompatible F) (bar F x) = 0) :
    x ∈ prim (n+1) (R n F) := by
  let g := (TensorProduct.map (readFull F n) (readFull F n)).comp
    ((Full.descend (W F) (fullCompatible F)).comp (bar F))
  have he : (affine F).weights (n+1) ≤ LinearMap.ker (cutMod (R n F) - g) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨e,L,hL,rfl⟩
    change (cutMod (R n F) - g) (cor (Arel F) (readList e L)) = 0
    unfold g
    rw [LinearMap.sub_apply,sub_eq_zero,LinearMap.comp_apply,LinearMap.comp_apply,bar_cor,
      Full.descend_cor]
    exact readFull_cut F n _ (by rw [readList,List.length_map,hL])
  have hh := he hx
  unfold g at hh
  rw [LinearMap.mem_ker,LinearMap.sub_apply,sub_eq_zero,LinearMap.comp_apply,
    LinearMap.comp_apply,hd,map_zero] at hh
  exact ⟨hx,LinearMap.mem_ker.mpr hh⟩

theorem quad_prim (x : A F) (hx : x ∈ (affine F).weights 3)
    (hd : Full.descend (W F) (fullCompatible F) (bar F x) = 0) :
    x ∈ prim 3 (R 2 F) :=
  prim_of_full F 2 x hx hd

local instance quadRatFuncInfinite : Infinite (RatFunc F) :=
  Infinite.of_injective (RatFunc.C : F →+* RatFunc F) (RatFunc.C : F →+* RatFunc F).injective

theorem diff_of_full (y : A (RatFunc F)) (hy : y ∈ (affine (RatFunc F)).weights (n+1))
    (hd : Full.descend (W (RatFunc F)) (fullCompatible (RatFunc F)) (bar (RatFunc F) y) = 0) :
    bar F (atPoint (0:F) y) = bar F (atPoint (1:F) y) := by
  rw [← sub_eq_zero,← map_sub,← LinearMap.mem_ker,bar_ker]
  exact R_le_all F _ (diff_mem (prim_of_full (RatFunc F) n y hy hd))

theorem quad_diff (y : A (RatFunc F)) (hy : y ∈ (affine (RatFunc F)).weights 3)
    (hd : Full.descend (W (RatFunc F)) (fullCompatible (RatFunc F)) (bar (RatFunc F) y) = 0) :
    bar F (atPoint (0:F) y) = bar F (atPoint (1:F) y) :=
  diff_of_full F 2 y hy hd

end GoncharovCut.Presentation.Spec
open GoncharovCut.Presentation.Spec
#print axioms prim_of_full
#print axioms diff_of_full
#print axioms quad_prim
#print axioms quad_diff
