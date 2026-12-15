import PairedPrescription
import PairWeak

/-!
# Prescription estimates for a finite family at the manuscript length

The same laws realize both weak limits and all prescribed marginal
estimates. The starting scale for the estimates may depend on the
finite family, the number N and the precision. The comparison integral
is PairedCount.reference, using elementary coordinates.
-/

noncomputable section
open NumberField Finset Real Filter WeightFive.FourierCount MeasureTheory
open scoped Classical Topology
namespace PairedPrescription
open GlobalSieve TileScales PairCondition PairedCount
open MainData (Coeff)
set_option maxHeartbeats 3800000
set_option synthInstance.maxHeartbeats 230000

variable {F : Type} [Field F] [NumberField F] {C : Type}
    (P : Family (Axis F) C)
    {S : ℕ → C → Finset (𝓞 F)} {w : ℕ → C → 𝓞 F → ℝ}

theorem small {N : ℕ} {ι : Type} {T : Finset ι} (hT : T.card ≤ 2*N) :
    T.card < length N := by unfold length; omega

/-- The inequality, positive denominator, exact fibre mass, and signed
test estimate, for every prescription in the specified size range. -/
def AtScale (S : C → Finset (𝓞 F)) (w : C → 𝓞 F → ℝ) (d : Coeff F) (N n : ℕ) (r q : ℝ) : Prop :=
  ∀ {ι : Type} [DecidableEq ι] [Fintype ι] (p : Frame ι C)
    {A B D : Finset ι} (g : Groups A B D (length N)) (T : Finset ι) (hT : T.card ≤ 2*N)
    (v : ι → 𝓞 F), (∀ i ∈ T, v i ∈ p.values S i) →
    slotBudget (p.labels A) (p.labels B) (p.labels D) (p.labels T) (2*length N) ∧
    0 < mass p S w T v ∧
    (∑ z ∈ fibre p S T v, mass p S w univ z) = mass p S w T v ∧
    ∀ ψ : (ι → FreePairs.Vec F) → ℝ, FullTest P p ψ (exp (q*n)) →
    |kernel p S w (height n) (length N) d A B D T v ψ -
      reference P p (height n) d g (T := T) (small hT) v ψ| ≤ exp (-r*n)

theorem atScale_of_marginals {d : Coeff F} {N n : ℕ} {r q : ℝ}
    {U : C → Finset (𝓞 F)} {u : C → 𝓞 F → ℝ}
    (hm : PairedCount.Marginals P U u d N (length N) n r q le_rfl) :
    AtScale P U u d N n r q := by
  intro ι _ _ p A B D g T ht v hv
  exact ⟨(manuscript_budget g p N).mpr le_rfl T ht,hm p g T ht v hv⟩

variable [Fintype C] (hg : ArcLaws.System F P S w) (hu : PairedCount.Uniform P S w)

include hg hu in
theorem finite_family {J : Type*} [Finite J] (d : J → Coeff F) (N : ℕ) (r q : ℝ)
    (hr : 0 ≤ r) (hq : 0 ≤ q) :
    ∀ᶠ n : ℕ in atTop, ∀ j : J, AtScale P (S n) (w n) (d j) N n r q := by
  refine eventually_all.mpr fun j => ?_
  filter_upwards [PairedCount.marginals P (d j) hg hu (N:=N) (R:=length N) le_rfl hr hq] with n hn
  exact atScale_of_marginals P hn

theorem prescription_laws [Nonempty C]
    (h : ∀ i : C, ∀ y ∈ P.Z i, ∀ v, mixedEmbedding.normAtPlace v (TileApprox.chart F y) ≠ 0) :
    ∃ (S : ℕ → C → Finset (𝓞 F)) (w : ℕ → C → 𝓞 F → ℝ),
      ArcLaws.System F P S w ∧
      (∀ i:C, Tendsto (fun t => PairWeak.law (S t i) (w t i) (PairWeak.scale (height t))) atTop
        (𝓝 (⟨P.μ i, P.prob i⟩ : ProbabilityMeasure (FreePairs.Vec F)))) ∧
      (∀ {ι : Type} (p : Frame ι C) (i : ι), Tendsto (fun t => PairWeak.law (p.values (S t) i)
        (p.marginal (S t) (w t) i) (PairWeak.scale ((height t)^2))) atTop
        (𝓝 (PairWeak.limitLaw P p i))) ∧
      ∀ {J : Type} [Finite J] (d : J → Coeff F) (N : ℕ) (r q : ℝ), 0 ≤ r → 0 ≤ q →
      ∀ᶠ n : ℕ in atTop, ∀ j : J, AtScale P (S n) (w n) (d j) N n r q := by
  obtain ⟨S,w,hg,_,hu⟩ := PairedCount.laws P h
  exact ⟨S,w,hg,PairWeak.elementary P hg, fun p i => PairWeak.paired P p i hg,
    fun d N r q hr hq => finite_family P hg hu d N r q hr hq⟩

end PairedPrescription
#print axioms PairedPrescription.small
#print axioms PairedPrescription.atScale_of_marginals
#print axioms PairedPrescription.finite_family
#print axioms PairedPrescription.prescription_laws
