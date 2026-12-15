import HeadCompact
import HeadGeometry
import SliceSpectrum
import AverageSpectrum
import TargetIntegral

/-!
# Uniform spectral estimates for actual block means

The constants depend only on the continuous data, the coefficient
and the number of free factors. The tail assignments and the test
itself can vary. No tensor product hypothesis is used here.
-/
noncomputable section
open NumberField Finset Real Filter MeasureTheory WeightFive.FourierCount
open scoped Classical
namespace MeanBounds
open MainData GlobalSieve CenterFamily TileScales ShiftedMain
set_option maxHeartbeats 3600000
set_option synthInstance.maxHeartbeats 200000

variable (F : Type) [Field F] [NumberField F] {C : Type*} [Fintype C]
    (P : Family (Axis F) C)
    {S : ℕ → C → Finset (𝓞 F)} {w : ℕ → C → 𝓞 F → ℝ}
    (h : ∀ i : C, ∀ y ∈ P.Z i, ∀ v, mixedEmbedding.normAtPlace v (TileApprox.chart F y) ≠ 0)
    (hg : FrozenLaws.Good F P S w)



theorem slice_norm {k : ℕ} {T : Finset C} {L : ℝ} (H : ℝ) (s : ℕ) (a : 𝓞 F)
    (x : Test F P k T L) (u : Fin k → Axis F → ℝ) (hu : ∀ j, u j ∈ P.Z (x.j j))
    (β : Axis F → ℝ) : ‖HeadSplit.slice H s a x β u‖ ≤ 1 := by
  letI := P.prob x.i
  unfold HeadSplit.slice
  refine (norm_integral_le_of_norm_le_const (C := 1) ?_).trans_eq (by simp)
  filter_upwards [GridIntegral.ae_support P x.i] with v hv
  rw [norm_mul, DisplacedPhase.norm_phase,mul_one]
  apply x.norm
  rintro (_|j)
  · exact hv
  · exact hu j

include h hg in
theorem uniform {a : 𝓞 F} (ha : a ≠ 0) (k : ℕ) :
    ∃ K E D : ℝ, 1 ≤ K ∧ 0 ≤ E ∧ 0 ≤ D ∧
    ∀ᶠ t : ℕ in atTop, ∀ (T : Finset C) (u : C → 𝓞 F), (∀ j ∈ T, u j ∈ S t j) →
      ∀ {T' : Finset C} {L : ℝ} (x : Test F P k T' L), 0 ≤ L →
      let H := height t
      let z := freeze a T u
      let M := mean H T.card z x
      let f := HeadSplit.slice H T.card z x
      Integrable (fun β => ‖M β‖^2) ∧ (∫ β, ‖M β‖^2) ≤ E ∧
      (∀ β, K ≤ ‖β‖ → ‖M β‖ ≤ D * ((P.L:ℝ)+P.B*L) / ‖β‖) ∧
      ∀ᵐ v ∂Measure.pi (fun j => P.μ (x.j j)),
        (∀ j, v j ∈ P.Z (x.j j)) ∧
        (∀ w, mixedEmbedding.normAtPlace w
          (RealShift.coeff H T.card z * ∏ j, TileApprox.chart F (v j)) ≠ 0) ∧
        (∀ β, ‖f β v‖ ≤ 1) ∧ Integrable (fun β => ‖f β v‖^2) ∧
          (∫ β, ‖f β v‖^2) ≤ E := by
  obtain ⟨Z,hc,hn,hz⟩ := HeadCompact.uniform F P h hg ha k
  obtain ⟨K,hK,hb⟩ := HeadGeometry.uniform F hc hn
  let R := ((Fintype.card (Axis F):ℝ)+1)*P.R
  let E := K * (volume.real (Metric.closedBall (0:EuclideanSpace ℝ (Axis F)) R) * P.B^2)
  let D := K * volume.real (Metric.closedBall (0:EuclideanSpace ℝ (Axis F)) (R+1))
  have kp := zero_lt_one.trans_le hK
  refine ⟨K,E,D,hK,by unfold E; positivity,by unfold D; positivity,?_⟩
  filter_upwards [hz] with t ht T u hu T' L x hl
  let H := height t
  let z := freeze a T u
  let f := HeadSplit.slice H T.card z x
  let μ := fun j => P.μ (x.j j)
  letI hμ (j) : IsProbabilityMeasure (μ j) := P.prob _
  have hs : ∀ᵐ v ∂Measure.pi μ, ∀ j, v j ∈ P.Z (x.j j) := by
    rw [ae_all_iff]
    exact fun j => (Measure.quasiMeasurePreserving_eval μ j).ae (GridIntegral.ae_support P _)
  have he (v : Fin k → Axis F → ℝ) (hv : ∀ j, v j ∈ P.Z (x.j j)) :
      Integrable (fun β => ‖f β v‖^2) ∧ (∫ β, ‖f β v‖^2) ≤ E ∧
        ∀ β, K ≤ ‖β‖ → ‖f β v‖ ≤ D * ((P.L:ℝ)+P.B*L) / ‖β‖ := by
    obtain ⟨B,hB,ho,hd⟩ := hb _ (ht T u hu x.j v hv)
    exact SliceSpectrum.bound H T.card z x v B hB hv hl hK ho hd
  have hw := AverageSpectrum.bound (Measure.pi μ) f (HeadSplit.joint H T.card z x)
    (HeadSplit.integrable H T.card z x) (hs.mono he) _ (TargetIntegral.mean_cont H T.card z x)
    (HeadSplit.split H T.card z x)
  refine ⟨hw.1,hw.2.1,hw.2.2,?_⟩
  filter_upwards [hs] with v hv
  exact ⟨hv,hn _ (ht T u hu x.j v hv),slice_norm F P H T.card z x v hv,(he v hv).1,(he v hv).2.1⟩

end MeanBounds
#print axioms MeanBounds.slice_norm
#print axioms MeanBounds.uniform
