import PairedPrescriptionTogether
import PairedSupportFamily

/-!
# A concrete finite frame for the paired counting application

Use the 6R original slots with no unused labels. Choose the laws
before the finite list of equations, the uniform bound on the
two mixed-space tests, and the desired accuracy. The equation
measure is defined once, independently of each prescription.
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

open PairedSupport PairWeak PairedPrescription NumberField.mixedEmbedding

def MixedTest (u : (ι → mixedSpace F) → ℝ) (M : ℝ) : Prop :=
  (∀ x ∈ mixedBlock P p, |u x| ≤ M) ∧
  (∀ x ∈ mixedBlock P p, ∀ y ∈ mixedBlock P p, |u x - u y| ≤ M * dist x y)

def AtScale (U : C → Finset (𝓞 F)) (w : C → 𝓞 F → ℝ)
    (d : Coeff F) (A B D : Finset ι) (N R n : ℕ) (M ε : ℝ) : Prop :=
  (∀ z ∈ p.support U, 0 ≤ solution p U w (height n) R d A B D z ∧
    (solution p U w (height n) R d A B D z ≠ 0 ↔ PairedCount.equation d A B D z)) ∧
  ∀ T : Finset ι, T.card ≤ 2*N → ∀ v : ι → 𝓞 F, (∀ i ∈ T, v i ∈ p.values U i) →
    0 < mass p U w T v ∧
    (∑ z ∈ fibre p U T v, mass p U w univ z) = mass p U w T v ∧
    ∀ f k : (ι → mixedSpace F) → ℝ, MixedTest P p f M → MixedTest P p k M →
    let ψ := fun x => f (mixed x) * k (mixed x)
    let y := JointPaired.scale (height n) v
    Tendsto (smallBall P p d A B D T y ψ) (𝓝[>] (0:ℝ)) (𝓝 (density P p d A B D T y ψ)) ∧
    |kernel p U w (height n) R d A B D T v ψ - kappa d * density P p d A B D T y ψ| ≤ ε

theorem at_scale {U : C → Finset (𝓞 F)} {w : C → 𝓞 F → ℝ}
    (hw : ∀ i, ∀ z ∈ U i, 0 < w i z) (g : Groups A B D R)
    {M ε : ℝ} (hM : 0 ≤ M) (d : Coeff F)
    (hc : Comparison P U w d N R n (2 * (M * max 1 ‖(TileApprox.chart F).toContinuousLinearMap‖)^2) ε) :
    AtScale P p U w d A B D N R n M ε := by
  constructor
  · intro z hz
    have hv := mass_pos p U w hw univ hz
    have hp : 0 < ((height n ^ 2)^R)^Fintype.card (Axis F) * mass p U w univ z := by
      unfold height
      positivity
    unfold solution
    split
    · exact ⟨hp.le,iff_of_true hp.ne' (by assumption)⟩
    · exact ⟨le_rfl,iff_of_false (not_not.mpr rfl) (by assumption)⟩
  intro T hT v hv
  obtain ⟨hpos,he,ht⟩ := hc p g T hT v hv
  refine ⟨hpos,he,?_⟩
  intro f k hf hk
  have hL := FullTest.of_mixed hM hf.1 hf.2
  have hK := FullTest.of_mixed hM hk.1 hk.2
  exact ht _ (hL.mul hK (mul_nonneg hM (zero_le_one.trans (le_max_left _ _))))

theorem paired_count (N R : ℕ) (hR : 10*N/3+1 ≤ R)
    (P : Family (Axis F) (Factors R))
    (h : ∀ i, ∀ y ∈ P.Z i, ∀ ν, normAtPlace ν (TileApprox.chart F y) ≠ 0) :
    ∃ (S : ℕ → Factors R → Finset (𝓞 F)) (w : ℕ → Factors R → 𝓞 F → ℝ),
      ArcLaws.System F P S w ∧
      DirectLabels.Groups.ElementaryUniform P S w ∧
      (∀ᶠ n : ℕ in atTop, Valid P (frame R) (S n) (w n) (height n)
        (exp ((n:ℝ)^2)) (2*atomCap F (Factors R) n)) ∧
      Tendsto (fun n => jointLaw (frame R) (S n) (w n) (height n)) atTop
        (𝓝 (ProbabilityMeasure.pi (fun i => limitLaw P (frame R) i))) ∧
      ∀ (J : Finset (Coeff F)) (M ε : ℝ), 0 ≤ M → 0 < ε →
        ∀ᶠ n : ℕ in atTop, ∀ d ∈ J,
          AtScale P (frame R) (S n) (w n) d (DirectLabels.block R 0) (DirectLabels.block R 1) (DirectLabels.block R 2) N R n M ε := by
  letI : Nonempty (Factors R) := ⟨⟨0,by omega⟩⟩
  obtain ⟨S,w,hg,_,he,hu⟩ := DirectLabels.Groups.simultaneous_laws P h
  refine ⟨S,w,hg,he,eventually_valid P _ hg,joint P _ hg,?_⟩
  intro J M ε hM hε
  filter_upwards [hg.sieve 0 0 le_rfl le_rfl,
    finite_uniform P hu J hR (2 * (M * max 1 ‖(TileApprox.chart F).toContinuousLinearMap‖)^2) ε hε]
    with n hv hc
  intro d hd
  exact at_scale P _ (fun i z hz => (hv.1.atom i z hz).1) (partition R) hM d (hc d hd)

end PairedDensity
#print axioms PairedDensity.at_scale
#print axioms PairedDensity.paired_count
