import GoncharovHodgeValues
import GoncharovHomologyChains
import GoncharovKRSVolume
import GoncharovLocalJoint

/-!
# A number-field reduction from cycle and realization data

The rational homology classes enter via the stabilization of general
linear groups. No dimension or determinant for the formal primitive
space appears among the assumptions. The scalar identity for Hodge
correlators is required only in the open disc. Only the last two
theorems use special-value data.
-/
noncomputable section
open scoped Classical TensorProduct
open NumberField Module PeriodCriterion GoncharovPeriod GoncharovHomology
open ZagierIntegral
namespace GoncharovCut.Presentation.Spec
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 480000
set_option synthInstance.maxSize 900
set_option maxRecDepth 4200

variable (F : Type) [Field F] [NumberField F] (i : ℕ) (η : ℝ) (hη : 0 < η)
    (a : ℕ → ℝ) (P : List ℂ → ℝ)
    (hP : ∀ σ, W F ≤ LinearMap.ker (Finsupp.linearCombination ℚ (hodgePull F i P σ)))
    (hh : DiscFormula i a P)
    (hc : ∀ j, j ≤ i → PlaceChains F (j+2))
    (T : ∀ j, j ≤ i → BarComparison F (j+2))

include hη hP hh hc T

theorem disc_input : PeriodInput F i η (rescale F a (hodgePeriods F (hodgePull F i P) hP)) :=
  recover_periods F i η hη _ (hodge_disc_values F i η a P hP hh)
    (fun j hj => Or.inl (primitiveBound_of_chains F i hc T j hj))

theorem depth_from_chains : Claim F i η :=
  depth_from_periods F i η hη _ (disc_input F i η hη a P hP hh hc T)

theorem dimensions_from_chains :
    ∀ j, j ≤ i → Module.Finite ℚ (LinearMap.ker (primitiveCut F j)) ∧
      Module.finrank ℚ (LinearMap.ker (primitiveCut F j)) =
        if Even (j+2) then InfinitePlace.nrComplexPlaces F else
          InfinitePlace.nrRealPlaces F + InfinitePlace.nrComplexPlaces F := by
  intro j hj
  rw [← card_places]
  exact Det.dimension _ _ ((disc_input F i η hη a P hP hh hc T).determinant j hj)

theorem named_from_chains (R : BBDR.Input F i) (hv : R.volume F i) :
    Claim F i η ∧ BBDR.Manuscript F i R η :=
  both_local F i η hη R (hodge_disc_functional F i η a P hP hh)
    (primitiveBound_of_chains F i hc T) hv

/-- For the value formula alone, the period comparison on a primitive basis
can replace the map on the integral cycle quotient. -/
theorem values_from_chains
    (b : Basis (Place F (i+2)) ℚ (LinearMap.ker (primitiveCut F i)))
    (B : Place F (i+2) → Reg F i)
    (h : BorelComparison F i a (hodgePeriods F (hodgePull F i P) hP) b B)
    (hv : BorelValue F i B) :
    Claim F i η ∧ ∃ v : Place F (i+2) → FormalZ F,
      (∀ j, sumBoundary F (globalValues F) i (v j) = 0) ∧ (∀ j, Supported F η (v j)) ∧
      (basis F i).det (fun j => classicalColumn F i (v j)) ≠ 0 ∧ ValueAt F i v := by
  have hp := disc_input F i η hη a P hP hh hc T
  have he := volume_from_borel F i a (hodgePeriods F (hodgePull F i P) hP) b B h hv
  obtain ⟨hd,v,hw,hl,hn,hz,_⟩ := local_joint F i η _ hp hη he
  exact ⟨hd,v,hw,hl,hn,hz⟩

end GoncharovCut.Presentation.Spec
open GoncharovCut.Presentation.Spec
#print axioms disc_input
#print axioms depth_from_chains
#print axioms dimensions_from_chains
#print axioms named_from_chains
#print axioms values_from_chains
