import GoncharovSpecRelations

/-!
# Grading and the coideal property of the specialization relations

Homogeneity is unconditional. Stability of the cumulative relations under
specializing a rational parameter implies compatibility of both the full
and the truncated cuts, as in Corollary 8.
-/
noncomputable section
open scoped Classical TensorProduct
namespace GoncharovCut.Presentation.Spec
set_option maxHeartbeats 3900000
set_option synthInstance.maxHeartbeats 380000
set_option maxRecDepth 3200
variable (F : Type*) [Field F]

theorem project_other {m n : ℕ} (hne : n ≠ m)
    {x : A F} (hx : x ∈ (affine F).weights n) :
    project (Arel F) (homogeneous_Arel F) m x = 0 := by
  have he : (affine F).weights n ≤ LinearMap.ker (project (Arel F) (homogeneous_Arel F) m) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨e,L,hL,rfl⟩
    change project _ _ _ (cor (Arel F) (readList e L)) = 0
    rw [project_cor,if_neg (by simp only [readList,List.length_map,hL,Nat.succ.injEq]; exact hne)]
  exact he hx

theorem homogeneous_allRel (m : ℕ) :
    allRel F ≤ (allRel F).comap (project _ (homogeneous_Arel F) m) := by
  apply allRel_le
  intro n x hx
  have hw : atPoint (0:F) x - atPoint (1:F) x ∈ (affine F).weights (n+1) :=
    Submodule.sub_mem _ (sp_weights _ _ hx.1) (sp_weights _ _ hx.1)
  rw [Submodule.mem_comap]
  by_cases he : n+1 = m
  · subst m
    rw [project_eq_self _ (basic_le_Arel F) (compatible_Arel F) _ _ hw]
    exact R_le_all F _ (diff_mem hx)
  · rw [project_other F he hw]
    exact Submodule.zero_mem _

theorem homogeneous_W : Homogeneous (W F) := by
  intro m x hx
  have h : (Arel F).mkQ x ∈ allRel F := hx
  have he := homogeneous_allRel F m h
  exact he

def bar : A F →ₗ[ℚ] Space (W F) :=
  (Arel F).liftQ (W F).mkQ (by rw [Submodule.ker_mkQ]; exact Arel_le_W F)

theorem bar_mkQ (u : Free F) : bar F ((Arel F).mkQ u) = (W F).mkQ u := rfl

theorem bar_cor (L : List F) : bar F (cor (Arel F) L) = cor (W F) L := rfl

theorem bar_ker : LinearMap.ker (bar F) = allRel F := by
  ext x
  obtain ⟨u,rfl⟩ := (Arel F).mkQ_surjective x
  rw [LinearMap.mem_ker,bar_mkQ,Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
  rfl

def barFull := (bar F).prodMap (LinearMap.id : Module.End ℚ (Full.G F))

theorem bar_cut :
    (TensorProduct.map (barFull F) (barFull F)).comp
      ((Full.d F).comp (Arel F).mkQ) = Full.cutLinear (W F) := by
  apply free_ext
  intro L
  rw [LinearMap.comp_apply,LinearMap.comp_apply,Full.cut_symbol]
  change TensorProduct.map _ _ (Full.d F (cor (Arel F) L)) = _
  rw [Full.d_cor]
  simp only [Full.cut_eq,Full.wedge,map_sum,map_sub,TensorProduct.map_tmul]
  rfl

variable (hs : Specializes F)
include hs

theorem primitive_specializes (n : ℕ) (a : F) {x : A (RatFunc F)}
    (hx : x ∈ prim (n+1) (R n (RatFunc F))) :
    TensorProduct.map (barFull F) (barFull F) (Full.d F (atPoint a x)) = 0 := by
  have he := prim_atPoint a _ (hs n a) hx
  have hT : R n F ≤ LinearMap.ker (bar F) := by rw [bar_ker]; exact R_le_all F n
  exact cutMod_factor LinearMap.id _ hT (LinearMap.mem_ker.mp he.2)

theorem full_compatible_W : Full.Compatible (W F) := by
  have he : allRel F ≤ LinearMap.ker
      ((TensorProduct.map (barFull F) (barFull F)).comp (Full.d F)) := by
    apply allRel_le
    intro n x hx
    rw [LinearMap.mem_ker,map_sub,LinearMap.comp_apply,LinearMap.comp_apply,
      primitive_specializes F hs n 0 hx,primitive_specializes F hs n 1 hx,sub_self]
  intro x hx
  rw [LinearMap.mem_ker,← bar_cut]
  exact he (show (Arel F).mkQ x ∈ allRel F from hx)

theorem compatible_W : Compatible (W F) :=
  Full.compatible_truncated (W F) (Arel_le_W F) (full_compatible_W F hs)

end GoncharovCut.Presentation.Spec
open GoncharovCut.Presentation.Spec
#print axioms homogeneous_allRel
#print axioms homogeneous_W
#print axioms bar_ker
#print axioms bar_cut
#print axioms primitive_specializes
#print axioms full_compatible_W
#print axioms compatible_W
