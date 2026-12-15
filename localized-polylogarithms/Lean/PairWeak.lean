import ArcLaws
import FreePairs
import GridIntegral
import PairConditionLaw

/-!
# Weak convergence for paired laws

Use the unit ideal discrepancy on closed boxes to obtain weak convergence
in the topology of probability measures. Push the independent product law
through multiplication, including all factorizations of each product.
This also gives convergence for partition cells with null frontier.
-/
noncomputable section
open NumberField Finset Filter MeasureTheory Real WeightFive.FourierCount
open scoped Classical Topology NNReal ENNReal
namespace PairWeak
open GlobalSieve TileScales FreePairs PairCondition
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 200000

section Atomic
variable {X α : Type*} [MeasurableSpace X] [MeasurableSingletonClass X]
    [Zero X] (s : Finset α) (w : α → ℝ) (z : α → X)

def atoms : Measure X := ∑ a ∈ s, ENNReal.ofReal (w a) • Measure.dirac (z a)

omit [Zero X] in
theorem atoms_apply (A : Set X) (hw : ∀ a ∈ s, 0 ≤ w a) :
    atoms s w z A = ENNReal.ofReal (∑ a ∈ s with z a ∈ A, w a) := by
  rw [atoms, Measure.finset_sum_apply, ENNReal.ofReal_sum_of_nonneg
    (fun a ha => hw a (mem_filter.mp ha).1),sum_filter]
  refine sum_congr rfl fun a _ => ?_
  by_cases h : z a ∈ A <;> simp [Measure.dirac_apply,h]

/-- The value at the finitely many initial, possibly unnormalized scales
is immaterial. -/
def law : ProbabilityMeasure X :=
  if h : IsProbabilityMeasure (atoms s w z) then ⟨atoms s w z,h⟩
  else ⟨Measure.dirac 0,inferInstance⟩

theorem law_eq (hw : ∀ a ∈ s, 0 ≤ w a) (ht : ∑ a ∈ s, w a = 1) :
    (law s w z : Measure X) = atoms s w z := by
  have he : IsProbabilityMeasure (atoms s w z) := by
    constructor
    rw [atoms_apply s w z _ hw]
    simp [ht]
  rw [law,dif_pos he]
  rfl

theorem law_apply (A : Set X) (hw : ∀ a ∈ s, 0 ≤ w a) (ht : ∑ a ∈ s, w a = 1) :
    ((law s w z A) : ℝ) = ∑ a ∈ s with z a ∈ A, w a := by
  rw [ProbabilityMeasure.coeFn_def, ENNReal.coe_toNNReal_eq_toReal,law_eq s w z hw ht,
    atoms_apply s w z _ hw,ENNReal.toReal_ofReal (sum_nonneg (fun a ha => hw a (mem_filter.mp ha).1))]

theorem integral_law (f : X → ℝ) (hw : ∀ a ∈ s, 0 ≤ w a) (ht : ∑ a ∈ s, w a = 1) :
    (∫ x, f x ∂(law s w z : Measure X)) = ∑ a ∈ s, w a * f (z a) := by
  rw [law_eq s w z hw ht,atoms,integral_finset_sum_measure]
  · refine sum_congr rfl fun a ha => ?_
    rw [integral_smul_measure,integral_dirac,ENNReal.toReal_ofReal (hw a ha),smul_eq_mul]
  · intro a _
    exact (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
end Atomic

section Elementary
variable {J : Type*} [Fintype J]

theorem boxes {ν : ProbabilityMeasure (J → ℝ)} {μ : ℕ → ProbabilityMeasure (J → ℝ)}
    (h : ∀ l r, Tendsto (fun t => (μ t (Set.Icc l r) : ℝ)) atTop
        (𝓝 (ν (Set.Icc l r) : ℝ))) :
    Tendsto μ atTop (𝓝 ν) := by
  let S : Set (Set (J → ℝ)) := {s | ∃ a b, s = Set.Icc a b}
  have hs : IsPiSystem S := by
    rintro _ ⟨a,b,rfl⟩ _ ⟨c,d,rfl⟩ _
    exact ⟨a ⊔ c, b ⊓ d, Set.Icc_inter_Icc⟩
  apply hs.tendsto_probabilityMeasure_of_tendsto_of_mem
  · rintro _ ⟨a,b,rfl⟩
    exact measurableSet_Icc
  · intro U hu x hx
    obtain ⟨r,hr,hrU⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hu.mem_nhds hx)
    refine ⟨Metric.closedBall x r,⟨fun j => x j - r, fun j => x j + r,?_⟩,
      Metric.closedBall_mem_nhds x hr,hrU⟩
    ext y
    rw [Metric.mem_closedBall,dist_pi_le_iff hr.le,Set.mem_Icc]
    simp only [← Metric.mem_closedBall,Real.closedBall_eq_Icc,Set.mem_Icc,forall_and]
    rfl
  · rintro _ ⟨l,r,rfl⟩
    exact NNReal.tendsto_coe.mp (h l r)
end Elementary

variable {F : Type} [Field F] [NumberField F] {C ι : Type*} [Fintype C]
  (P : Family (Axis F) C) {S : ℕ → C → Finset (𝓞 F)} {w : ℕ → C → 𝓞 F → ℝ}

abbrev scale (H : ℝ) : 𝓞 F → Vec F := AmbientTile.scaled (RingOfIntegers.basis F) H

theorem elementary (G : ArcLaws.System F P S w) (i : C) :
    Tendsto (fun t => law (S t i) (w t i) (scale (height t))) atTop
      (𝓝 (⟨P.μ i, P.prob i⟩ : ProbabilityMeasure (Vec F))) := by
  apply boxes
  intro l r
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hd : Tendsto (fun t : ℕ => exp (-(t:ℝ))) atTop (𝓝 0) :=
    tendsto_exp_neg_atTop_nhds_zero.comp tendsto_natCast_atTop_atTop
  filter_upwards [G.sieve 1 0 zero_le_one le_rfl, hd.eventually (gt_mem_nhds hε)] with t h ht
  have hr : BoxLoss.Rectangle (Set.Icc l r) l r := by
    refine ⟨Set.Subset.rfl,fun y hy => ?_⟩
    exact ⟨fun i => (Set.mem_univ_pi.mp hy i).1.le, fun i => (Set.mem_univ_pi.mp hy i).2.le⟩
  rw [Real.dist_eq,law_apply _ _ _ _ (fun a ha => (h.1.atom i a ha).1.le) (h.1.total i)]
  have he := GridIntegral.rectangle h.1 (by simp) i _ measurableSet_Icc l r hr
  rw [neg_one_mul] at he
  exact he.trans_lt ht

theorem continuous_pair (F : Type) [Field F] [NumberField F] :
    Continuous (Function.uncurry (pair F)) := by
  let e := TileApprox.chart F
  exact e.symm.continuous.comp ((e.continuous.comp continuous_fst).mul
    (e.continuous.comp continuous_snd))

def productLaw (μ ν : ProbabilityMeasure (Vec F)) : ProbabilityMeasure (Vec F) :=
  (μ.prod ν).map (continuous_pair F).measurable.aemeasurable

variable (p : Frame ι C) (i : ι)

section Push
variable (U : C → Finset (𝓞 F)) (a : C → 𝓞 F → ℝ) (H : ℝ)
  (ha : ∀ j, ∀ x ∈ U j, 0 < a j x) (ht : ∀ j, ∑ x ∈ U j, a j x = 1)

omit [Fintype C] [NumberField F] in
theorem marginal_test (f : 𝓞 F → ℝ) :
    (∑ z ∈ p.values U i, p.marginal U a i z * f z) =
      ∑ x ∈ U (p.left i), a (p.left i) x *
        ∑ y ∈ U (p.right i), a (p.right i) y * f (x*y) := by
  calc
    _ = ∑ z : p.Draw U i, p.atom U a i z * f (z.1.val * z.2.val) := by
      apply sum_image'
      intro z _
      rw [Frame.marginal,← sum_filter,sum_mul]
      refine sum_congr rfl fun y hy => ?_
      rw [(mem_filter.mp hy).2]
    _ = _ := by
      rw [Fintype.sum_prod_type]
      simp only [Frame.atom, mul_assoc, ← mul_sum]
      rw [← Finset.sum_coe_sort (U (p.left i))]
      refine sum_congr rfl fun x _ => ?_
      rw [← Finset.sum_coe_sort (U (p.right i))]

include ha ht in
omit [Fintype C] in
theorem product_eq :
    law (p.values U i) (p.marginal U a i) (scale (H^2)) =
      productLaw (law (U (p.left i)) (a (p.left i)) (scale H))
        (law (U (p.right i)) (a (p.right i)) (scale H)) := by
  apply ProbabilityMeasure.toMeasure_injective
  apply Measure.ext
  intro A hA
  apply (ENNReal.toReal_eq_toReal (measure_ne_top _ _) (measure_ne_top _ _)).mp
  rw [← measureReal_def,← measureReal_def,← integral_indicator_one hA,
    ← integral_indicator_one hA,integral_law _ _ _ _
      (fun x hx => (p.marginal_pos U a ha i x hx).le) (p.marginal_total U a ht i),
    marginal_test p i U a (fun x => A.indicator 1 (scale (H^2) x))]
  let μ := law (U (p.left i)) (a (p.left i)) (scale H)
  let ν := law (U (p.right i)) (a (p.right i)) (scale H)
  have hi : Integrable (A.indicator (1 : Vec F → ℝ)) (productLaw μ ν : Measure (Vec F)) :=
    (integrable_const (1 : ℝ)).indicator hA
  rw [productLaw,ProbabilityMeasure.toMeasure_map,ProbabilityMeasure.toMeasure_prod] at hi ⊢
  rw [integral_map (continuous_pair F).measurable.aemeasurable hi.aestronglyMeasurable,
    integral_prod (fun x => A.indicator (1 : Vec F → ℝ) (Function.uncurry (pair F) x))
      (hi.comp_measurable (continuous_pair F).measurable)]
  unfold μ ν
  rw [integral_law _ _ _ _ (fun x hx => (ha _ x hx).le) (ht _)]
  refine sum_congr rfl fun x _ => ?_
  rw [integral_law _ _ _ _ (fun y hy => (ha _ y hy).le) (ht _)]
  simp only [Function.uncurry,scale,FreePairs.pair_scaled]

end Push

def limitLaw : ProbabilityMeasure (Vec F) :=
  productLaw (⟨P.μ (p.left i), P.prob _⟩ : ProbabilityMeasure (Vec F))
    ⟨P.μ (p.right i), P.prob _⟩

omit [Fintype C] in
theorem limitLaw_eq :
    (limitLaw P p i : Measure (Vec F)) =
      ((P.μ (p.left i)).prod (P.μ (p.right i))).map (Function.uncurry (pair F)) := rfl

/-- The actual probability laws on the paired, scaled products converge weakly. -/
theorem paired (G : ArcLaws.System F P S w) :
    Tendsto (fun t => law (p.values (S t) i) (p.marginal (S t) (w t) i)
      (scale ((height t)^2))) atTop (𝓝 (limitLaw P p i)) := by
  have hprod := (ProbabilityMeasure.continuous_prod.tendsto _).comp
    ((elementary P G (p.left i)).prodMk_nhds (elementary P G (p.right i)))
  have h := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hprod (continuous_pair F)
  apply h.congr'
  filter_upwards [G.sieve 0 0 le_rfl le_rfl] with t ht
  exact (product_eq p i (S t) (w t) (height t)
    (fun j x hx => (ht.1.atom j x hx).1) ht.1.total).symm

/-- Every continuity cell of the limiting product law has convergent mass.
The sum uses exact paired atoms, each counted once. -/
theorem cell (G : ArcLaws.System F P S w) (A : Set (Vec F))
    (hA : (limitLaw P p i : Measure (Vec F)) (frontier A) = 0) :
    Tendsto (fun t => ∑ z ∈ p.values (S t) i with scale ((height t)^2) z ∈ A,
      p.marginal (S t) (w t) i z) atTop (𝓝 ((limitLaw P p i : Measure (Vec F)).real A)) := by
  have h := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto (paired P p i G)
    ((ProbabilityMeasure.null_iff_toMeasure_null _ _).mpr hA)
  apply (NNReal.tendsto_coe.mpr h).congr'
  filter_upwards [G.sieve 0 0 le_rfl le_rfl] with t ht
  exact law_apply _ _ _ A (fun x hx =>
    (p.marginal_pos (S t) (w t) (fun j z hz => (ht.1.atom j z hz).1) i x hx).le)
    (p.marginal_total (S t) (w t) ht.1.total i)

end PairWeak
#print axioms PairWeak.elementary
#print axioms PairWeak.product_eq
#print axioms PairWeak.paired
#print axioms PairWeak.cell
