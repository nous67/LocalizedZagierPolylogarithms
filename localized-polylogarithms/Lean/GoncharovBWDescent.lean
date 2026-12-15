import GoncharovBWAffine
import GoncharovSpecFinal

/-!
# The scalar dilogarithm on the formal quotient

Invariance on the two specializations of a weight-two primitive kills
the relations in that weight. All other weights are killed already on
the affine presentation. Conversely, any scalar functional with the
prescribed values on classical symbols gives this invariance.
-/
noncomputable section
open GoncharovCut GoncharovCut.Presentation GoncharovCut.Presentation.Spec ZagierIntegral
namespace GoncharovBW
set_option maxHeartbeats 3600000
set_option synthInstance.maxHeartbeats 330000
set_option maxRecDepth 3500

variable {F : Type*} [Field F] (σ : F →+* ℂ)
    (h : ∀ z : ℂ, globalPeriod 2 (1-z) = -globalPeriod 2 z)
    (hs : ∀ y : A (RatFunc F), y ∈ (affine (RatFunc F)).weights 2 →
      cutMod (R 1 (RatFunc F)) y = 0 →
      affineD σ h (atPoint (0:F) y) = affineD σ h (atPoint (1:F) y))

include hs in
theorem affineD_rel : allRel F ≤ LinearMap.ker (affineD σ h) := by
  apply allRel_le
  intro n y hy
  rw [LinearMap.mem_ker,map_sub,sub_eq_zero]
  by_cases hn : n = 1
  · subst n
    exact hs y hy.1 (LinearMap.mem_ker.mp hy.2)
  have hne : n+1 ≠ 2 := by omega
  have hm (a : F) : atPoint a y ∈ (affine F).weights (n+1) := sp_weights _ _ hy.1
  rw [affineD_other σ h _ hne _ (hm 0),affineD_other σ h _ hne _ (hm 1)]

def formalD : Space (W F) →ₗ[ℚ] ℝ :=
  (W F).liftQ ((affineD σ h).comp (Arel F).mkQ) (fun _ hx => affineD_rel σ h hs hx)

theorem formalD_bar (y : A F) : formalD σ h hs (bar F y) = affineD σ h y := by
  obtain ⟨x,rfl⟩ := (Arel F).mkQ_surjective y
  rw [bar_mkQ,formalD,Submodule.mkQ_apply,Submodule.liftQ_apply]
  rfl

theorem formalD_list (L : List F) : formalD σ h hs (cor (W F) L) = triValue σ L := by
  rw [← bar_cor,formalD_bar,affineD_list]

theorem formalD_cor (a b c : F) :
    formalD σ h hs (cor (W F) [a,b,c]) = -globalPeriod 2 (σ ((c-b)/(a-b))) :=
  formalD_list σ h hs _

variable [Infinite F]

theorem formalD_poly (x : F) :
    formalD σ h hs ((formal F).poly 2 x) = globalPeriod 2 (σ x) := by
  change formalD σ h hs (-cor (W F) [1,0,x]) = _
  rw [map_neg,formalD_cor,neg_neg,sub_zero,sub_zero,div_one]

theorem formalD_other (n : ℕ) (hn : n ≠ 2) (x : Space (W F))
    (hx : x ∈ (formal F).weights n) : formalD σ h hs x = 0 := by
  suffices (formal F).weights n ≤ LinearMap.ker (formalD σ h hs) from this hx
  apply Submodule.span_le.mpr
  rintro _ ⟨e,L,hl,rfl⟩
  change formalD σ h hs (cor (W F) (readList e L)) = 0
  rw [← bar_cor,formalD_bar]
  exact affineD_other σ h n hn _ ((affine F).cor_mem_weights
    (L := readList e L) (by rw [readList,List.length_map,hl]))

theorem specialization_of_formal (T : Space (W F) →ₗ[ℚ] ℝ)
    (ht : ∀ x : F, T ((formal F).poly 2 x) = globalPeriod 2 (σ x))
    (y : A (RatFunc F)) (hy : y ∈ (affine (RatFunc F)).weights 2)
    (hc : cutMod (R 1 (RatFunc F)) y = 0) :
    affineD σ h (atPoint (0:F) y) = affineD σ h (atPoint (1:F) y) := by
  have he (x : A F) (hx : x ∈ (affine F).weights 2) : affineD σ h x = T (bar F x) := by
    obtain ⟨c,rfl⟩ := weight_two_sum F x hx
    have hp (t : F) : bar F ((affine F).poly 2 t) = (formal F).poly 2 t := by
      change bar F (-cor (Arel F) [1,0,t]) = -cor (W F) [1,0,t]
      rw [map_neg,bar_cor]
    simp only [map_sum,map_smul,hp,ht,affineD_poly]
  have hm (a : F) : atPoint a y ∈ (affine F).weights 2 := sp_weights _ _ hy
  have hk : bar F (atPoint (0:F) y - atPoint (1:F) y) = 0 := by
    rw [← LinearMap.mem_ker,bar_ker]
    exact R_le_all F 2 (diff_mem (n := 1) ⟨hy,LinearMap.mem_ker.mpr hc⟩)
  rw [map_sub,sub_eq_zero] at hk
  rw [he _ (hm 0),he _ (hm 1),hk]

end GoncharovBW
open GoncharovBW
#print axioms affineD_rel
#print axioms formalD
#print axioms formalD_bar
#print axioms formalD_poly
#print axioms formalD_other
#print axioms specialization_of_formal
