import PairWeakCompact
import WeightedDensity

/-!
# Compact sets with Lipschitz probability densities

On a nonempty bounded regular closed set we use the distance to its
complement, divided by its integral. This is globally Lipschitz and
positive on the entire interior. All support parameters can be chosen
simultaneously for a finite family, including nonsmooth boxes.
-/
noncomputable section
open Finset Filter MeasureTheory Real Metric
open scoped Classical Topology NNReal ENNReal
namespace PairWeak
open GlobalSieve
set_option maxHeartbeats 2500000

variable {J C : Type*} [Fintype J]

/-- Every point where a continuous density is positive belongs to the
measure support. -/
theorem positive_support (P : Family J C) (i : C) {x : J → ℝ} (hx : 0 < P.ρ i x) :
    x ∈ (P.μ i).support := by
  rw [Measure.support_eq_forall_isOpen]
  intro U hxU hU
  have hg : IsOpen (Function.support (P.ρ i)) :=
    isOpen_ne_fun (P.lip i).continuous continuous_const
  have he : 0 < (P.μ i).real U := by
    rw [P.density i _ hU.measurableSet]
    apply (integral_pos_iff_support_of_nonneg (WeightedDensity.nonneg P i)
      (WeightedDensity.rho_integrable P i).integrableOn).mpr
    rw [Measure.restrict_apply hg.measurableSet]
    exact (hg.inter hU).measure_pos _ ⟨x,hx.ne',hxU⟩
  by_contra! hn
  have hz : P.μ i U = 0 := nonpos_iff_eq_zero.mp hn
  simp [measureReal_def,hz] at he

variable [Nonempty J]

def bump (K : Set (J → ℝ)) (x : J → ℝ) : ℝ := infDist x Kᶜ

theorem bump_positive {K : Set (J → ℝ)} (hc : IsCompact K)
    {x : J → ℝ} (hx : x ∈ interior K) : 0 < bump K x := by
  have hne : Kᶜ.Nonempty := by
    obtain ⟨y,_,hy⟩ := Set.not_subset.mp
      (show ¬(Set.univ : Set (J → ℝ)) ⊆ K from fun h =>
        hc.ne_univ (Set.univ_subset_iff.mp h))
    exact ⟨y,hy⟩
  exact (infDist_pos_iff_notMem_closure hne).mp (by rwa [closure_compl,Set.notMem_compl_iff])

omit [Nonempty J] in
theorem bump_integrable {K : Set (J → ℝ)} (hc : IsCompact K) :
    Integrable (bump K) volume := by
  have h : Continuous (bump K) := (lipschitz_infDist_pt Kᶜ).continuous
  apply h.integrable_of_hasCompactSupport
  apply HasCompactSupport.of_support_subset_isCompact hc
  intro x hx
  by_contra hn
  exact hx (infDist_zero_of_mem hn)

def mass (K : Set (J → ℝ)) := ∫ x, bump K x

theorem mass_pos {K : Set (J → ℝ)} (hc : IsCompact K) (hne : (interior K).Nonempty) :
    0 < mass K := by
  obtain ⟨x,hx⟩ := hne
  exact integral_pos_of_integrable_nonneg_nonzero (lipschitz_infDist_pt Kᶜ).continuous
    (bump_integrable hc) (fun _ => infDist_nonneg) (bump_positive hc hx).ne'

variable [Fintype C]

theorem family (K : C → Set (J → ℝ)) (hc : ∀ i, IsCompact (K i))
    (hr : ∀ i, closure (interior (K i)) = K i) (hne : ∀ i, (interior (K i)).Nonempty) :
    ∃ P : Family J C, P.Z = K ∧ (∀ i, P.Z i ⊆ (P.μ i).support) ∧
      ∀ i, ∀ x ∈ interior (P.Z i), 0 < P.ρ i x := by
  let m := fun i => mass (K i)
  have hp (i) : 0 < m i := mass_pos (hc i) (hne i)
  let a := fun i => (⟨(m i)⁻¹, (inv_pos.mpr (hp i)).le⟩ : ℝ≥0)
  let L := univ.sup a
  let f := fun i x => (a i : ℝ) * bump (K i) x
  have hnonneg (i) : 0 ≤ f i := fun _ => mul_nonneg (a i).property infDist_nonneg
  have hpos i x (hx : x ∈ interior (K i)) : 0 < f i x :=
    mul_pos (inv_pos.mpr (hp i)) (bump_positive (hc i) hx)
  have hoff i x (hx : x ∉ K i) : f i x = 0 := by
    change (a i : ℝ) * infDist x (K i)ᶜ = 0
    rw [infDist_zero_of_mem hx,mul_zero]
  have hi i : Integrable (f i) volume := (bump_integrable (hc i)).const_mul _
  have htot i : (∫ x, f i x) = 1 := by
    unfold f
    rw [integral_const_mul]
    exact inv_mul_cancel₀ (hp i).ne'
  have hl i : LipschitzWith L (f i) := by
    refine LipschitzWith.weaken (K := a i) ?_ (le_sup (f := a) (mem_univ i))
    apply LipschitzWith.of_dist_le_mul
    intro x y
    have hb : dist (bump (K i) x) (bump (K i) y) ≤ dist x y := by
      simpa using (lipschitz_infDist_pt (K i)ᶜ).dist_le_mul x y
    unfold f
    rw [Real.dist_eq,← mul_sub,abs_mul,abs_of_nonneg (a i).property,← Real.dist_eq]
    exact mul_le_mul_of_nonneg_left hb (a i).property
  let ν := fun i => volume.withDensity (fun x => ENNReal.ofReal (f i x))
  have hd (i) (U) (hu : MeasurableSet U) :
      ν i U = ENNReal.ofReal (∫ x in U, f i x) := by
    rw [ofReal_integral_eq_lintegral_ofReal (hi i).integrableOn (ae_of_all _ (hnonneg i))]
    exact withDensity_apply _ hu
  have hprob i : IsProbabilityMeasure (ν i) :=
    ⟨by rw [hd i _ MeasurableSet.univ,setIntegral_univ,htot,ENNReal.ofReal_one]⟩
  obtain ⟨R,hR⟩ := (isCompact_iUnion hc).isBounded.exists_norm_le
  obtain ⟨B,hB⟩ := (isCompact_iUnion (fun i =>
    (hc i).image (hl i).continuous)).isBounded.exists_norm_le
  have hu i x : f i x ≤ max B 0 := by
    by_cases hx : x ∈ K i
    · exact (le_norm_self _).trans ((hB _ (Set.mem_iUnion.mpr ⟨i,x,hx,rfl⟩)).trans
        (le_max_left _ _))
    · rw [hoff i x hx]; exact le_max_right _ _
  let P : Family J C :=
    { μ := ν, prob := hprob, Z := K, ρ := f, R := max R 0, B := max B 0, L := L,
      hR := le_max_right _ _, hB := le_max_right _ _, compact := hc,
      bound := fun i x hx => (hR x (Set.mem_iUnion.mpr ⟨i,hx⟩)).trans (le_max_left _ _),
      lip := hl, off := hoff, upper := hu,
      density := fun i U hU => by
        rw [measureReal_def,hd i U hU,ENNReal.toReal_ofReal (integral_nonneg (hnonneg i))] }
  refine ⟨P,rfl,?_,hpos⟩
  intro i
  change K i ⊆ (P.μ i).support
  rw [← hr i]
  exact closure_minimal (fun x hx => positive_support P i (hpos i x hx)) Measure.isClosed_support

end PairWeak
#print axioms PairWeak.positive_support
#print axioms PairWeak.family
