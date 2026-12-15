import PairedApplication
import PairedSupportBox

/-!
# Normalized logarithmic boxes with no density or sieve data supplied

Here all centers are one. The full product density is the pushforward
of two elementary laws, with strict positivity on the open box. The
weak convergence and the estimate use the very same arrays of masses.
-/
noncomputable section
open NumberField Finset Filter MeasureTheory WeightFive.FourierCount Metric Real
open scoped Classical Topology
namespace PairedDensity
open GlobalSieve MainData TileScales PairCondition PairedCount HeadGeometry
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 340000
set_option synthInstance.maxSize 780
set_option maxRecDepth 3800
variable {F : Type} [Field F] [NumberField F] {C : Type*} {ι : Type}
    (P : Family (Axis F) C) (p : Frame ι C) [DecidableEq ι] [Fintype ι]
    {A B D T : Finset ι} {N R n : ℕ}

open PairedSupport PairWeak PairedPrescription

theorem normalized_count (F : Type) [Field F] [NumberField F] (N : ℕ) :
    let R := 10*N/3+1
    ∃ (P : Family (Axis F) (Factors R)) (Q : Family (Axis F) (Pairs R))
      (S : ℕ → Factors R → Finset (𝓞 F)) (w : ℕ → Factors R → 𝓞 F → ℝ),
      P.Z = (fun _ => halfBox F) ∧ Q.Z = (fun _ => DirectBox.box F) ∧
      Q.μ = PairWeak.μ P (frame R) ∧
      (∀ i, ∀ z ∈ interior (Q.Z i), 0 < Q.ρ i z) ∧
      ArcLaws.System F P S w ∧
      DirectLabels.Groups.ElementaryUniform P S w ∧
      (∀ᶠ n : ℕ in atTop, Valid P (frame R) (S n) (w n) (height n)
        (exp ((n:ℝ)^2)) (2*atomCap F (Factors R) n)) ∧
      Tendsto (fun n => jointLaw (frame R) (S n) (w n) (height n)) atTop
        (𝓝 (ProbabilityMeasure.pi (fun i => limitLaw P (frame R) i))) ∧
      (∀ U : Set (Pairs R → FreePairs.Vec F), volume (frontier U) = 0 →
        Tendsto (fun n => ∑ z ∈ (frame R).support (S n)
          with (fun i => PairWeak.scale ((height n)^2) (z i)) ∈ U,
          ∏ i, (frame R).marginal (S n) (w n) i (z i))
          atTop (𝓝 ((Measure.pi Q.μ).real U))) ∧
      ∀ (J : Finset (Coeff F)) (M ε : ℝ), 0 ≤ M → 0 < ε →
        ∀ᶠ n : ℕ in atTop, ∀ d ∈ J,
          AtScale P (frame R) (S n) (w n) d
            (DirectLabels.block R 0) (DirectLabels.block R 1) (DirectLabels.block R 2) N R n M ε := by
  intro R
  obtain ⟨P,Q,hP,hu,hμ,hQ,hpos⟩ := PairedSupport.normalized F (frame R)
  obtain ⟨S,w,hg,he,hv,hw,hc⟩ := paired_count N R le_rfl P hu
  refine ⟨P,Q,S,w,hP,hQ,hμ,hpos,hg,he,hv,hw,?_,hc⟩
  intro U hU
  rw [hμ]
  exact PairedSupport.joint_volume_cell P (frame R) hu hg U hU

end PairedDensity
#print axioms PairedDensity.normalized_count
