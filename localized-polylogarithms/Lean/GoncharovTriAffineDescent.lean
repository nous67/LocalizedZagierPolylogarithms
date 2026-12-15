import GoncharovTriAffine

/-!
# Descent of the scalar weight-three functional

Only specialization of primitives of weight three needs to be tested.
The affine functional kills every other weight before passing to the
quotient, and specialization preserves each weight.
-/
noncomputable section
open GoncharovCut GoncharovCut.Presentation GoncharovCut.Presentation.Spec
namespace GoncharovBW
set_option maxHeartbeats 3500000
set_option synthInstance.maxHeartbeats 340000
set_option maxRecDepth 3700

variable {F : Type} [Field F] (P : F → ℝ) (h0 : P 0 = 0) (hi : ∀ x : F, P x⁻¹ = P x)
    (hs : ∀ y : A (RatFunc F), y ∈ (affine (RatFunc F)).weights 3 →
      cutMod (R 2 (RatFunc F)) y = 0 →
      affineT P h0 hi (atPoint (0:F) y) = affineT P h0 hi (atPoint (1:F) y))

include hs in
theorem affineT_rel : allRel F ≤ LinearMap.ker (affineT P h0 hi) := by
  apply allRel_le
  intro n y hy
  rw [LinearMap.mem_ker,map_sub,sub_eq_zero]
  by_cases hn : n = 2
  · subst n
    exact hs y hy.1 (LinearMap.mem_ker.mp hy.2)
  have hne : n+1 ≠ 3 := by omega
  have hm (a : F) : atPoint a y ∈ (affine F).weights (n+1) := sp_weights _ _ hy.1
  rw [affineT_other P h0 hi _ hne _ (hm 0),affineT_other P h0 hi _ hne _ (hm 1)]

def formalT : Space (W F) →ₗ[ℚ] ℝ :=
  (W F).liftQ ((affineT P h0 hi).comp (Arel F).mkQ) (fun _ hx => affineT_rel P h0 hi hs hx)

theorem formalT_bar (y : A F) : formalT P h0 hi hs (bar F y) = affineT P h0 hi y := by
  obtain ⟨x,rfl⟩ := (Arel F).mkQ_surjective y
  rw [bar_mkQ,formalT,Submodule.mkQ_apply,Submodule.liftQ_apply]
  rfl

theorem formalT_list (L : List F) : formalT P h0 hi hs (cor (W F) L) = quadWord P L := by
  rw [← bar_cor,formalT_bar,affineT_list]

theorem formalT_cor (a b c d : F) :
    formalT P h0 hi hs (cor (W F) [a,b,c,d]) = quad P a b c d :=
  formalT_list P h0 hi hs _

theorem formalT_other [Infinite F] (n : ℕ) (hn : n ≠ 3) (x : Space (W F))
    (hx : x ∈ (formal F).weights n) : formalT P h0 hi hs x = 0 := by
  suffices (formal F).weights n ≤ LinearMap.ker (formalT P h0 hi hs) from this hx
  apply Submodule.span_le.mpr
  rintro _ ⟨e,L,hl,rfl⟩
  change formalT P h0 hi hs (cor (W F) (readList e L)) = 0
  rw [formalT_list,quadWord_other _ _ (by rw [readList,List.length_map,hl]; omega)]

theorem specialization_of_formalT (T : Space (W F) →ₗ[ℚ] ℝ)
    (ht : ∀ a b c d : F, T (cor (W F) [a,b,c,d]) = quad P a b c d)
    (y : A (RatFunc F)) (hy : y ∈ (affine (RatFunc F)).weights 3)
    (hc : cutMod (R 2 (RatFunc F)) y = 0) :
    affineT P h0 hi (atPoint (0:F) y) = affineT P h0 hi (atPoint (1:F) y) := by
  have he (x : A F) (hx : x ∈ (affine F).weights 3) : affineT P h0 hi x = T (bar F x) := by
    obtain ⟨c,rfl⟩ := weight_three_sum F x hx
    simp only [map_sum,map_smul,bar_cor,ht,affineT_cor]
  have hm (a : F) : atPoint a y ∈ (affine F).weights 3 := sp_weights _ _ hy
  have hk : bar F (atPoint (0:F) y - atPoint (1:F) y) = 0 := by
    rw [← LinearMap.mem_ker,bar_ker]
    exact R_le_all F 3 (diff_mem (n := 2) ⟨hy,LinearMap.mem_ker.mpr hc⟩)
  rw [map_sub,sub_eq_zero] at hk
  rw [he _ (hm 0),he _ (hm 1),hk]

end GoncharovBW
open GoncharovBW
#print axioms affineT_rel
#print axioms formalT
#print axioms formalT_bar
#print axioms formalT_cor
#print axioms formalT_other
#print axioms specialization_of_formalT
