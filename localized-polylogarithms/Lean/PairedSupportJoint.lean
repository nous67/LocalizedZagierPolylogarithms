import PairedSupport
import PairedCountLaws
import Mathlib.MeasureTheory.Measure.FiniteMeasurePi

/-!
# Joint laws on actual tuples of paired labels

Identify the law on finite tuples with the product of its normalized
marginals. This gives joint weak convergence, including continuity sets
which need not be rectangles. All conclusions use the same choice of
elementary laws as the estimates on signed marginals.
-/
noncomputable section
open NumberField Finset Filter MeasureTheory Real WeightFive.FourierCount
open scoped Classical Topology NNReal ENNReal
namespace PairedSupport
open GlobalSieve TileScales FreePairs PairCondition PairWeak
set_option maxHeartbeats 3500000
set_option synthInstance.maxHeartbeats 230000

variable {F : Type} [Field F] [NumberField F] {C ι : Type*}
  (P : Family (Axis F) C) (p : Frame ι C)

section PiLaw
variable {I α X : Type*} [Fintype I] [MeasurableSpace X] [MeasurableSingletonClass X] [Zero X]
       (s : I → Finset α) (w : I → α → ℝ) (z : I → α → X)
       (hw : ∀ i, ∀ a ∈ s i, 0 ≤ w i a) (ht : ∀ i, ∑ a ∈ s i, w i a = 1)

omit [Zero X] in
private theorem atom_ite {β : Type*} (u : Finset β) (v : β → ℝ) (f : β → X) (A : Set X) :
    atoms u v f A = ∑ x ∈ u, if f x ∈ A then ENNReal.ofReal (v x) else 0 := by
  rw [atoms,Measure.finset_sum_apply]
  exact sum_congr rfl fun a _ => by
    by_cases ha : f a ∈ A <;> simp [Measure.dirac_apply,ha]

include hw ht in
theorem pi_law : law (Fintype.piFinset s) (fun x => ∏ i, w i (x i)) (fun x i => z i (x i)) =
    ProbabilityMeasure.pi (fun i => law (s i) (w i) (z i)) := by
  apply ProbabilityMeasure.toMeasure_injective
  rw [ProbabilityMeasure.toMeasure_pi]
  symm
  refine Measure.pi_eq fun A _ => ?_
  have hc : ∀ x ∈ Fintype.piFinset s, 0 ≤ ∏ i, w i (x i) :=
    fun x hx => prod_nonneg fun i _ => hw i _ ((Fintype.mem_piFinset.mp hx) i)
  have he : ∑ x ∈ Fintype.piFinset s, ∏ i, w i (x i) = 1 := by
    rw [← Finset.prod_univ_sum s w]
    simp [ht]
  rw [law_eq _ _ _ hc he,atom_ite]
  have hl (i : I) : (law (s i) (w i) (z i) : Measure X) (A i) =
      ∑ x ∈ s i, if z i x ∈ A i then ENNReal.ofReal (w i x) else 0 := by
    rw [law_eq _ _ _ (hw i) (ht i),atom_ite]
  simp only [hl,Set.mem_univ_pi]
  rw [Finset.prod_univ_sum]
  refine sum_congr rfl fun x hx => ?_
  rw [Fintype.prod_ite_zero, ENNReal.ofReal_prod_of_nonneg
    (fun i _ => hw i (x i) ((Fintype.mem_piFinset.mp hx) i))]

end PiLaw

variable [Fintype C] {S : ℕ → C → Finset (𝓞 F)} {w : ℕ → C → 𝓞 F → ℝ}

theorem eventually_valid (G : ArcLaws.System F P S w) :
    ∀ᶠ t : ℕ in atTop, Valid P p (S t) (w t) (height t) (exp ((t:ℝ)^2)) (2*atomCap F C t) := by
  filter_upwards [G.sieve 0 0 le_rfl le_rfl] with t ht
  exact paired_valid P p _ _ (by unfold atomCap; dsimp only; unfold height; positivity) ht.1

variable [Fintype ι]

def jointLaw (U : C → Finset (𝓞 F)) (u : C → 𝓞 F → ℝ) (H : ℝ) :=
  law (p.support U) (fun z => ∏ i, p.marginal U u i (z i)) (fun z i => scale (H^2) (z i))

theorem joint (G : ArcLaws.System F P S w) :
    Tendsto (fun t => jointLaw p (S t) (w t) (height t)) atTop
      (𝓝 (ProbabilityMeasure.pi (fun i => limitLaw P p i))) := by
  have h : Tendsto (fun t i => law (p.values (S t) i) (p.marginal (S t) (w t) i)
      (scale ((height t)^2))) atTop (𝓝 (fun i => limitLaw P p i)) :=
    tendsto_pi_nhds.mpr fun i => PairWeak.paired P p i G
  have hj := (ProbabilityMeasure.continuous_pi.tendsto _).comp h
  apply hj.congr'
  filter_upwards [eventually_valid P p G] with t ht
  exact (pi_law (p.values (S t)) (p.marginal (S t) (w t)) (fun _ => scale ((height t)^2))
    (fun i a ha => (ht.atom i a ha).1.le) ht.total).symm

/-- Masses of arbitrary continuity sets of the joint law, using the
actual weight of each distinct tuple of products. -/
theorem joint_cell (G : ArcLaws.System F P S w) (A : Set (ι → Vec F))
    (hA : Measure.pi (fun i => (limitLaw P p i : Measure (Vec F))) (frontier A) = 0) :
    Tendsto (fun t => ∑ z ∈ p.support (S t)
      with (fun i => scale ((height t)^2) (z i)) ∈ A, ∏ i, p.marginal (S t) (w t) i (z i))
      atTop (𝓝 ((Measure.pi (fun i => (limitLaw P p i : Measure (Vec F)))).real A)) := by
  have h := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto (joint P p G)
    ((ProbabilityMeasure.null_iff_toMeasure_null _ _).mpr hA)
  apply (NNReal.tendsto_coe.mpr h).congr'
  filter_upwards [G.sieve 0 0 le_rfl le_rfl,eventually_valid P p G] with t hg ht
  exact law_apply (p.support (S t)) (fun z => ∏ i, p.marginal (S t) (w t) i (z i))
    (fun z i => scale ((height t)^2) (z i)) A
    (fun z hz => prod_nonneg fun i _ =>
      (ht.atom i _ ((Fintype.mem_piFinset.mp hz) i)).1.le)
    (p.law_total (S t) (w t) hg.1.total)

open MainData (Coeff)

/-- The laws are chosen before the pairing, equation, weight or tolerance.
The comparison in the signed marginal estimate is still the elementary
integral. -/
theorem laws [Nonempty C]
    (h : ∀ i : C, ∀ y ∈ P.Z i, ∀ v, mixedEmbedding.normAtPlace v (TileApprox.chart F y) ≠ 0) :
    ∃ (S : ℕ → C → Finset (𝓞 F)) (w : ℕ → C → 𝓞 F → ℝ),
      ArcLaws.System F P S w ∧
      (∀ {I : Type} [Fintype I] (f : Frame I C),
        (∀ᶠ t : ℕ in atTop, Valid P f (S t) (w t) (height t) (exp ((t:ℝ)^2)) (2*atomCap F C t)) ∧
        Tendsto (fun t => jointLaw f (S t) (w t) (height t)) atTop
          (𝓝 (ProbabilityMeasure.pi (fun i => limitLaw P f i)))) ∧
      ∀ (d : Coeff F) (N R : ℕ) (hR : 10*N/3+1 ≤ R) (r q : ℝ), 0 ≤ r → 0 ≤ q →
        ∀ᶠ n : ℕ in atTop, PairedCount.Marginals P (S n) (w n) d N R n r q hR := by
  obtain ⟨S,w,hg,hm⟩ := PairedCount.marginal_laws P h
  exact ⟨S,w,hg,fun f => ⟨eventually_valid P f hg,joint P f hg⟩,hm⟩

end PairedSupport

#print axioms PairedSupport.pi_law
#print axioms PairedSupport.eventually_valid
#print axioms PairedSupport.joint
#print axioms PairedSupport.joint_cell
#print axioms PairedSupport.laws
