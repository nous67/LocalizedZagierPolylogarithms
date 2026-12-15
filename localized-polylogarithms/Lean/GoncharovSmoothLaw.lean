import PairWeakFamily
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
# A common smooth probability law on a regular compact set

Take a smooth function with open support equal to the interior, then
normalize its integral. Regular closedness gives the required support
for the probability measure, including all boundary points.
-/
noncomputable section
open GlobalSieve MeasureTheory
open scoped Classical ContDiff ENNReal NNReal
namespace GoncharovBox
set_option maxHeartbeats 3200000

theorem smooth_family {J : Type} [Fintype J] (C : Type) (K : Set (J → ℝ))
    (hc : IsCompact K) (hr : closure (interior K) = K) (hne : (interior K).Nonempty) :
    ∃ P : Family J C, P.Z = (fun _ => K) ∧ (∀ i, P.Z i ⊆ (P.μ i).support) ∧
      (∀ i, ∀ x ∈ interior (P.Z i), 0 < P.ρ i x) ∧
      (∀ i, ContDiff ℝ ∞ (P.ρ i)) ∧ (∀ i j, P.ρ i = P.ρ j) ∧ (∀ i j, P.μ i = P.μ j) := by
  obtain ⟨g,hg,hd,hb⟩ := (isOpen_interior (s := K)).exists_smooth_support_eq
  have hpos (x : J → ℝ) : 0 ≤ g x := (hb ⟨x,rfl⟩).1
  have hgc : HasCompactSupport g :=
    HasCompactSupport.of_support_subset_isCompact hc (by rw [hg]; exact interior_subset)
  have hgi : Integrable g volume := hd.continuous.integrable_of_hasCompactSupport hgc
  obtain ⟨x,hx⟩ := hne
  let m := ∫ y, g y
  have hm : 0 < m := integral_pos_of_integrable_nonneg_nonzero hd.continuous hgi hpos
    (show g x ≠ 0 from (show x ∈ Function.support g by rwa [hg]))
  let f := fun y => m⁻¹ * g y
  have hf : ContDiff ℝ ∞ f := contDiff_const.mul hd
  have hoff (y) (hy : y ∉ K) : f y = 0 := by
    have hz : g y = 0 := by
      by_contra hn
      exact hy (interior_subset (show y ∈ interior K by rw [← hg]; exact hn))
    simp [f,hz]
  have hfc : HasCompactSupport f :=
    HasCompactSupport.of_support_subset_isCompact hc (fun y hy => by_contra fun h => hy (hoff y h))
  obtain ⟨L,hL⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hfc hf (by simp)
  have hnonneg (y) : 0 ≤ f y := mul_nonneg (inv_pos.mpr hm).le (hpos y)
  have hstrict y (hy : y ∈ interior K) : 0 < f y :=
    mul_pos (inv_pos.mpr hm) (lt_of_le_of_ne (hpos y)
      (Ne.symm (show g y ≠ 0 from (show y ∈ Function.support g by rwa [hg]))))
  have hi : Integrable f volume := hgi.const_mul _
  have htot : (∫ y, f y) = 1 := by
    unfold f
    rw [integral_const_mul]
    exact inv_mul_cancel₀ hm.ne'
  let ν := volume.withDensity (fun y => ENNReal.ofReal (f y))
  have hν (U) (hU : MeasurableSet U) : ν U = ENNReal.ofReal (∫ y in U, f y) := by
    rw [ofReal_integral_eq_lintegral_ofReal hi.integrableOn (ae_of_all _ hnonneg)]
    exact withDensity_apply _ hU
  have hprob : IsProbabilityMeasure ν :=
    ⟨by rw [hν _ MeasurableSet.univ,setIntegral_univ,htot,ENNReal.ofReal_one]⟩
  obtain ⟨R,hR⟩ := hc.isBounded.exists_norm_le
  let P : Family J C :=
    { μ := fun _ => ν, prob := fun _ => hprob, Z := fun _ => K, ρ := fun _ => f,
      R := max R 0, B := m⁻¹, L := L, hR := le_max_right _ _, hB := (inv_pos.mpr hm).le,
      compact := fun _ => hc, bound := fun _ y hy => (hR y hy).trans (le_max_left _ _),
      lip := fun _ => hL, off := fun _ => hoff,
      upper := fun _ y => mul_le_of_le_one_right (inv_pos.mpr hm).le (hb ⟨y,rfl⟩).2,
      density := fun _ U hU => by
        rw [measureReal_def,hν U hU,ENNReal.toReal_ofReal (integral_nonneg hnonneg)] }
  refine ⟨P,rfl,?_,fun _ => hstrict,fun _ => hf,fun _ _ => rfl,fun _ _ => rfl⟩
  intro i
  change K ⊆ (P.μ i).support
  rw [← hr]
  exact closure_minimal (fun y hy => PairWeak.positive_support P i (hstrict y hy))
    Measure.isClosed_support

end GoncharovBox
#print axioms GoncharovBox.smooth_family
