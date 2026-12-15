import GoncharovNearNeg
import GoncharovArchFinal
import GoncharovQuadFinal

/-!
# Reduction of simultaneous localized generation through weight three

The localized pairs already cover the first coordinate. Thus their span
is the full product exactly when its intersection with the second axis
contains every pure trilogarithm. One sufficient condition is that the
trilogarithms near minus one span the classical weight-three space.
-/
noncomputable section
open NumberField PeriodCriterion Goncharov
open scoped Classical
namespace GoncharovCut.Presentation.Spec
set_option maxHeartbeats 5400000
set_option synthInstance.maxHeartbeats 440000
set_option synthInstance.maxSize 860
set_option maxRecDepth 3900

variable (F : Type) [Field F] [NumberField F] (η : ℝ)

private def pairLow : (formal F).Letters 1 →ₗ[ℚ] Space (W F) :=
  ((formal F).K (degree 1 0)).subtype.comp (LinearMap.proj 0)

private def pairHigh : (formal F).Letters 1 →ₗ[ℚ] Space (W F) :=
  ((formal F).K (degree 1 1)).subtype.comp (LinearMap.proj 1)

/-- Pure weight-three coordinates obtained by cancelling weight two. -/
def isolatedThree : Submodule ℚ (Space (W F)) :=
  (pairSpan F η ⊓ LinearMap.ker (pairLow F)).map (pairHigh F)

private theorem pair_eq (x y : (formal F).Letters 1)
    (h₀ : pairLow F x = pairLow F y) (h₁ : pairHigh F x = pairHigh F y) : x = y := by
  funext i
  fin_cases i
  · exact Subtype.ext h₀
  · exact Subtype.ext h₁

theorem pureThree_mem_iff (x : F) :
    pureThree F x ∈ pairSpan F η ↔ (formal F).poly 3 x ∈ isolatedThree F η := by
  constructor
  · exact fun h => ⟨_,⟨h,LinearMap.mem_ker.mpr (pureThree_left F x)⟩,pureThree_right F x⟩
  · rintro ⟨y,⟨hy,hl⟩,hr⟩
    have he := pair_eq F y (pureThree F x)
      ((LinearMap.mem_ker.mp hl).trans (pureThree_left F x).symm)
      (hr.trans (pureThree_right F x).symm)
    exact he ▸ hy

variable (hη : 0 < η)
include hη

theorem pair_low_surjective (z : (formal F).Letters 1) :
    ∃ y ∈ pairSpan F η, pairLow F y = pairLow F z := by
  have he : (formal F).K 2 =
      Submodule.span ℚ (Set.range fun x : Points F η => (formal F).poly 2 x.val) :=
    (formal F).primitive_span 0 (asUnit (F:=F) (η:=η)) (weight_two_number_field F η hη).1 0
  have hl : (formal F).K 2 ≤ (pairSpan F η).map (pairLow F) := by
    rw [he]
    apply Submodule.span_le.mpr
    rintro _ ⟨x,rfl⟩
    exact ⟨_,pair_column_mem F η x,rfl⟩
  exact hl (show pairLow F z ∈ (formal F).K 2 from (z 0).property)

theorem claim_iff_isolatedThree :
    Claim F 1 η ↔ (formal F).K 3 ≤ isolatedThree F η := by
  constructor
  · intro hc
    have he : (formal F).K 3 =
        Submodule.span ℚ (Set.range fun x : Points F η => (formal F).poly 3 x.val) :=
      (formal F).primitive_span 1 (asUnit (F:=F) (η:=η)) hc.1 1
    rw [he]
    apply Submodule.span_le.mpr
    rintro _ ⟨x,rfl⟩
    apply (pureThree_mem_iff F η x.val).mp
    rw [show pairSpan F η = ⊤ from hc.1]
    exact Submodule.mem_top
  · intro hh
    have hs : pairSpan F η = ⊤ := by
      apply top_unique
      intro z _
      obtain ⟨y,hy,he⟩ := pair_low_surjective F η hη z
      obtain ⟨t,⟨ht,hk⟩,et⟩ :=
        hh (show pairHigh F (z-y) ∈ (formal F).K 3 from ((z-y) 1).property)
      have he' : t = z-y := pair_eq F t (z-y)
        (by rw [map_sub,he,sub_self]; exact hk) et
      rw [he'] at ht
      exact (sub_add_cancel z y) ▸ (pairSpan F η).add_mem ht hy
    exact ⟨hs,(formal F).depthResult_of_generation 1 (asUnit (F:=F) (η:=η)) hs
      (independent F) (anti F) (jacobi F)⟩

theorem claim_iff_pureThree :
    Claim F 1 η ↔ ∀ x : F, (pairSpan F η).mkQ (pureThree F x) = 0 := by
  constructor
  · intro hc x
    rw [Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero,show pairSpan F η = ⊤ from hc.1]
    exact Submodule.mem_top
  · intro h
    apply (claim_iff_isolatedThree F η hη).mpr
    refine le_trans (show (formal F).K 3 ≤ (formal F).weights 3 from inf_le_left)
      ((weight_three_le F).trans ?_)
    apply Submodule.span_le.mpr
    rintro _ ⟨x,rfl⟩
    exact (pureThree_mem_iff F η x).mp ((Submodule.Quotient.mk_eq_zero _).mp (h x))

theorem claim_iff_local_pureThree :
    Claim F 1 η ↔
      (formal F).K 3 = Submodule.span ℚ ((formal F).poly 3 '' {x | region F η x}) ∧
      ∀ x : F, region F η x → (pairSpan F η).mkQ (pureThree F x) = 0 := by
  constructor
  · intro hc
    refine ⟨?_,fun x _ => (claim_iff_pureThree F η hη).mp hc x⟩
    have he : (formal F).K 3 =
        Submodule.span ℚ (Set.range fun x : Points F η => (formal F).poly 3 x.val) :=
      (formal F).primitive_span 1 (asUnit (F:=F) (η:=η)) hc.1 1
    rw [he]
    apply congrArg (Submodule.span ℚ)
    ext y
    exact ⟨fun ⟨x,hx⟩ => ⟨x.val,x.property,hx⟩,fun ⟨x,hx,he⟩ => ⟨⟨x,hx⟩,he⟩⟩
  · rintro ⟨he,h⟩
    rw [claim_iff_isolatedThree F η hη,he]
    apply Submodule.span_le.mpr
    rintro _ ⟨x,hx,rfl⟩
    exact (pureThree_mem_iff F η x).mp ((Submodule.Quotient.mk_eq_zero _).mp (h x hx))

theorem claim_of_near_neg
    (hs : (formal F).K 3 ≤ Submodule.span ℚ ((formal F).poly 3 ''
      {y : F | ∀ σ : InfinitePlace F, ‖σ.embedding y + 1‖ < min η (1/4)})) :
    Claim F 1 η := by
  apply (claim_iff_isolatedThree F η hη).mpr
  refine hs.trans (Submodule.span_le.mpr ?_)
  rintro _ ⟨y,hy,rfl⟩
  exact (pureThree_mem_iff F η y).mp (pureThree_near_neg F η hη y hy)

end GoncharovCut.Presentation.Spec
open GoncharovCut.Presentation.Spec
#print axioms pureThree_mem_iff
#print axioms pair_low_surjective
#print axioms claim_iff_isolatedThree
#print axioms claim_iff_pureThree
#print axioms claim_iff_local_pureThree
#print axioms claim_of_near_neg
