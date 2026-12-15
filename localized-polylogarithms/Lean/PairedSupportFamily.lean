import PairedSupportExplicit

/-!
# Paired laws as a family of compactly supported Lipschitz densities

The inverse multiplier and reciprocal Jacobian are bounded uniformly on
each compact support. This allows using the product labels in analytic
arguments formulated for GlobalSieve.Family.
-/
noncomputable section
open NumberField Finset Filter MeasureTheory Real WeightFive.FourierCount
open scoped Classical Topology NNReal ENNReal
namespace PairedSupport
open GlobalSieve TileScales FreePairs PairCondition PairWeak
set_option maxHeartbeats 700000
set_option synthInstance.maxHeartbeats 230000

variable {F : Type} [Field F] [NumberField F] {C ι : Type*}
  (P : Family (Axis F) C) (p : Frame ι C)

variable (hu : ∀ j, ∀ x ∈ P.Z j, ∀ v, mixedEmbedding.normAtPlace v (TileApprox.chart F x) ≠ 0)
    (i : ι)

def rev (x : Vec F) := action ((TileApprox.chart F).symm
  (HeadGeometry.reciprocal (TileApprox.chart F x)))

theorem rev_apply (x z : Vec F) : rev x z = inverse x z := by
  change pair F _ _ = _
  rw [pair,ContinuousLinearEquiv.apply_symm_apply]
  rfl

def costAt (x : Vec F) : ℝ := |(action x).det|⁻¹ * ((P.L:ℝ) * ‖rev x‖)

theorem kernel_lip (x : ↥(P.Z (p.left i))) (z w : Vec F) :
    ‖kernel P p i x z - kernel P p i x w‖ ≤ costAt P x.val * dist z w := by
  have he : dist (inverse x.val z) (inverse x.val w) ≤ ‖rev x.val‖ * dist z w := by
    rw [← rev_apply,← rev_apply,dist_eq_norm,dist_eq_norm,← map_sub]
    exact (rev x.val).le_opNorm _
  rw [kernel,kernel,← mul_sub,norm_mul,Real.norm_of_nonneg (by positivity : 0 ≤ |(action x.val).det|⁻¹),
    ← dist_eq_norm,costAt,mul_assoc,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact ((P.lip _).dist_le_mul _ _).trans (mul_le_mul_of_nonneg_left he (by positivity))

include hu

theorem continuous_cost : ContinuousOn (costAt P) (P.Z (p.left i)) := by
  have hr := (HeadGeometry.continuousOn_reciprocal
    (Z := TileApprox.chart F '' P.Z (p.left i)) (by
      rintro _ ⟨x,hx,rfl⟩
      exact hu _ x hx)).comp (TileApprox.chart F).continuous.continuousOn
        (Set.mapsTo_image _ _)
  have hi : ContinuousOn rev (P.Z (p.left i)) :=
    continuous_action.comp_continuousOn ((TileApprox.chart F).symm.continuous.comp_continuousOn hr)
  have hd := ContinuousLinearMap.continuous_det.comp (continuous_action (F := F))
  exact (hd.abs.continuousOn.inv₀ (fun x hx => abs_ne_zero.mpr (det_ne _ (hu _ _ hx)))).mul
    (continuousOn_const.mul hi.norm)

theorem density_lip : ∃ L : ℝ≥0, LipschitzWith L (density P p i) := by
  obtain ⟨B,hB⟩ := ((P.compact _).image_of_continuousOn
    (continuous_cost P p hu i)).isBounded.exists_norm_le
  refine ⟨⟨max B 0, le_max_right _ _⟩,LipschitzWith.of_dist_le_mul fun z w => ?_⟩
  rw [dist_eq_norm,density,density,← integral_sub (kernel_integrable P p hu i z)
    (kernel_integrable P p hu i w)]
  refine (norm_integral_le_of_norm_le_const (C := max B 0 * dist z w) ?_).trans_eq (by simp)
  apply ae_of_all
  intro x
  refine (kernel_lip P p i x z w).trans (mul_le_mul_of_nonneg_right ?_ dist_nonneg)
  exact (le_norm_self _).trans ((hB _ ⟨x.val,x.property,rfl⟩).trans (le_max_left _ _))

variable [Fintype ι]

theorem family :
    ∃ Q : Family (Axis F) ι, Q.μ = μ P p ∧ Q.Z = region P p ∧ Q.ρ = density P p := by
  choose L hL using density_lip P p hu
  obtain ⟨R,hR⟩ := (isCompact_iUnion (compact_region P p)).isBounded.exists_norm_le
  obtain ⟨B,hB⟩ := (isCompact_iUnion (fun i =>
    (compact_region P p i).image (continuous_density P p hu i))).isBounded.exists_norm_le
  have hb i z : density P p i z ≤ max B 0 := by
    by_cases hz : z ∈ region P p i
    · exact (le_norm_self _).trans ((hB _ (Set.mem_iUnion.mpr ⟨i,z,hz,rfl⟩)).trans
        (le_max_left _ _))
    · rw [density_off P p hu i z hz]; exact le_max_right _ _
  let Q : Family (Axis F) ι :=
    { μ := μ P p, prob := fun i => inferInstance, Z := region P p, ρ := density P p,
      R := max R 0, B := max B 0, L := univ.sup L,
      hR := le_max_right _ _, hB := le_max_right _ _, compact := compact_region P p,
      bound := fun i x hx => (hR x (Set.mem_iUnion.mpr ⟨i,hx⟩)).trans (le_max_left _ _),
      lip := fun i => (hL i).weaken (le_sup (f := L) (mem_univ i)),
      off := density_off P p hu, upper := hb, density := density_real P p hu }
  exact ⟨Q,rfl,rfl,rfl⟩

end PairedSupport

#print axioms PairedSupport.density_lip
#print axioms PairedSupport.family
