import PairedSupportBox
import PairedApplication
/-!
# The counting estimate on normalized logarithmic boxes

Choose the half-boxes and their positive paired family, then obtain
the signed estimate for arbitrary finite lists of coefficient triples.
-/
noncomputable section
open NumberField Finset Filter MeasureTheory Real WeightFive.FourierCount
open scoped Classical Topology NNReal ENNReal
namespace PairedSupport
open GlobalSieve TileScales FreePairs PairCondition PairWeak
set_option maxHeartbeats 3500000
set_option synthInstance.maxHeartbeats 230000

variable {F : Type} [Field F] [NumberField F]
open PairedPrescription PairedDensity
open MainData (Coeff)

theorem normalized_count (N R : ℕ) (hR : 10*N/3+1 ≤ R) :
    ∃ (A : Family (Axis F) (Factors R)) (Q : Family (Axis F) (Pairs R))
      (S : ℕ → Factors R → Finset (𝓞 F)) (w : ℕ → Factors R → 𝓞 F → ℝ),
      Q.μ = μ A (frame R) ∧ Q.Z = (fun _ => DirectBox.box F) ∧
      (∀ i, ∀ z ∈ interior (Q.Z i), 0 < Q.ρ i z) ∧
      ∀ (J : Finset (Coeff F)) (M ε : ℝ), 0 ≤ M → 0 < ε →
        ∀ᶠ n : ℕ in atTop, ∀ d ∈ J,
          PairedDensity.AtScale A (frame R) (S n) (w n) d (DirectLabels.block R 0)
            (DirectLabels.block R 1) (DirectLabels.block R 2) N R n M ε := by
  obtain ⟨A,Q,_,hu,hμ,hz,hp⟩ := normalized (F:=F) (p:=frame R)
  obtain ⟨S,w,_,_,_,_,hc⟩ := PairedDensity.paired_count N R hR A hu
  exact ⟨A,Q,S,w,hμ,hz,hp,hc⟩

#print axioms normalized_count
end PairedSupport
