import GoncharovFiberSmooth
import GoncharovIndependence
import GoncharovNumberField

/-!
# Common positivity for every finite family of positive triples

The chart depends on the finite list, the individual restricted forms
on their own equation. The proof uses the same family of laws for every
member of the list. No positivity or smooth independence is assumed.
-/
noncomputable section
open NumberField WeightFive.FourierCount MeasureTheory
open GlobalSieve DirectLabels.Groups PeriodCriterion DirectSymbol
open GoncharovFamily GoncharovArithmetic GoncharovBox GoncharovSample
open ZagierComparison (G Labels Valid)
open scoped Classical TensorProduct
namespace Goncharov
set_option maxHeartbeats 7300000
set_option synthInstance.maxHeartbeats 450000
set_option synthInstance.maxSize 620
set_option maxRecDepth 3900

variable (F : Type) [Field F] [NumberField F] (i : ℕ) {η : ℝ} (hη : 0 < η)

theorem scaled_independence (R : ℝ) (hr : 0 < R) (d : MainData.Coeff F)
    (hd : d.TotallyPositive) (hroom : Room F (G i) R hr d) :
    Independence F i hη R hr d :=
  independence_of_smooth F i hη R hr d (GoncharovFiber.smoothSlices F i R hr d hd hroom hη)

theorem positive_family {K : Type*} [Finite K] (D : K → MainData.Coeff F)
    (hd : ∀ k, (D k).TotallyPositive) :
    ∃ P : Family (Axis F) (Labels i),
      (∀ j, ∀ y ∈ P.Z j, ∀ v, mixedEmbedding.normAtPlace v (TileApprox.chart F y) ≠ 0) ∧
      (∀ j, P.Z j ⊆ (P.μ j).support) ∧
      ∀ k, Positive P (D k) (G i) (obs F i hη (D k)) := by
  obtain ⟨r,h,hr⟩ := common_room F (G i) (by omega) D
  obtain ⟨_,hs,_,hn⟩ := laws_spec F i r h
  refine ⟨laws F i r h,hn,hs,fun k => ?_⟩
  exact positive_of_independence F i r h (D k) hη
    (scaled_independence F i hη r h (D k) (hd k) (hr.2 k))

include hη in
theorem finite_family {K : Type*} [Finite K] (D : K → MainData.Coeff F)
    (hd : ∀ k, (D k).TotallyPositive) :
    ∃ S : Labels i → Finset (𝓞 F), Valid F i S ∧
      ∀ k, RestrictionRank.Restriction (SymbolRows.small (fun j => ↥(S j)) (i+2))
        (fun x : GoncharovFamily.Solution F i S (D k) η => x.val)
        (tests F i (GoncharovFamily.arg F i S (D k) η)) := by
  obtain ⟨P,hP,hs,hp⟩ := positive_family F i hη D hd
  exact GoncharovFamily.restriction F i hη P D hP hs hp

theorem common : CommonLaws F i hη {d | d.TotallyPositive} :=
  fun d hd => positive_family F i hη (powers i d)
    (fun k => d.power_positive hd (k.val+1) (Nat.succ_pos _))

end Goncharov
#print axioms Goncharov.scaled_independence
#print axioms Goncharov.positive_family
#print axioms Goncharov.finite_family
#print axioms Goncharov.common
