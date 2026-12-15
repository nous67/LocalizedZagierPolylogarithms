import GoncharovEdgeComparisonRegulator
import GoncharovLocalJoint
import ZagierCovolumeCheck

/-!
# Number-field formulas from periods near the midpoint

For depth and the localized zeta determinant one can use a separate
open neighborhood in every weight, including weights two and three.
No value on or outside the unit circle enters the hypotheses. We get
a basis of the given arithmetic space whose images under the specified
edge are the formal classes of the same localized integral cycles.

This route does not assert a regulator identity on arbitrary integral
cycles. The proof for that stronger conclusion uses global evaluations.
-/
noncomputable section
open scoped Classical TensorProduct
open Module NumberField PeriodCriterion
set_option maxHeartbeats 5800000
set_option synthInstance.maxHeartbeats 470000
set_option synthInstance.maxSize 900
set_option maxRecDepth 4100

namespace GoncharovCut.Presentation.Spec.EdgeRealization
open Goncharov GoncharovPeriod GoncharovPeriod.KRS ZagierIntegral

variable (F : Type) [Field F] [NumberField F]
    (E : ℕ → Type) [∀ n, AddCommGroup (E n)] [∀ n, Module ℚ (E n)]
    (R : EdgeRealization F E) (a : ℕ → ℝ)
    (H : ∀ j, Place F (j+2) → R.C →ₗ[ℚ] ℝ)
    (r : ∀ j, E (j+2) →ₗ[ℚ] Reg F j)

/-- The radius for a weight need not work in the next weight. -/
def LocalEvaluation : Prop :=
  ∀ j : ℕ, a (j+2) ≠ 0 ∧ ∃ ε : ℝ, 0 < ε ∧
    ∀ (x : Points F ε) (σ : Place F (j+2)),
      (H j σ (R.ρ.symm ((formal F).poly (j+2) x.val,0)) : ℂ) =
        literal (j+2) (a (j+2)) (σ.val.embedding x.val)

/-- Localized integral cycles, the determinant and their exact edge classes. -/
def LocalFormula (i : ℕ) (η : ℝ) : Prop :=
  ∃ w : Place F (i+2) → BBDR.Cycle F i,
    (∀ j, Supported F η (w j).val) ∧
    (basis F i).det (fun j => classicalColumn F i (w j).val) ≠ 0 ∧
    ValueAt F i (fun j => (w j).val) ∧
    ∃ b : Basis (Place F (i+2)) ℚ (E (i+2)),
      ∀ j, R.ρ (R.edge (i+2) (b j)) = ((toFormal F i (w j).val).val,0)

variable (hl : LocalEvaluation F E R a H)
    (hp : BorelProportional F E R a H r) (hb : ∀ j, BBDR.BorelLaw F j (r j))

include hl in
theorem common_neighborhood (i : ℕ) (η : ℝ) (hη : 0 < η) :
    ∃ ε, 0 < ε ∧ ε ≤ η ∧ SymbolValues F i ε (rescale F a (rawCoordinates F E R H)) := by
  choose t ht hval using fun j => (hl j).2
  have aux : ∃ ε : ℝ, 0 < ε ∧ ε ≤ η ∧ ∀ j, j ≤ i → ε ≤ t j := by
    induction i with
    | zero =>
      exact ⟨min η (t 0),lt_min hη (ht 0),min_le_left _ _,fun j hj =>
        (show j = 0 by omega).symm ▸ min_le_right _ _⟩
    | succ i ih =>
      obtain ⟨δ,hδ,hle,hu⟩ := ih
      refine ⟨min δ (t (i+1)),lt_min hδ (ht _),(min_le_left _ _).trans hle,fun j hj => ?_⟩
      rcases eq_or_lt_of_le hj with rfl|h
      · exact min_le_right _ _
      exact (min_le_left _ _).trans (hu j (by omega))
  obtain ⟨ε,hε,hle,hu⟩ := aux
  refine ⟨ε,hε,hle,fun j hj x σ => ?_⟩
  have hx : region F (t j) x.val := fun τ =>
    (x.property τ).trans_le (min_le_min (hu j hj) le_rfl)
  change (lead (j+2) (a (j+2))).re⁻¹ *
    H j σ (R.ρ.symm ((formal F).poly (j+2) x.val,0)) = _
  apply coordinate (by omega) (hl j).1
  rw [hval j ⟨x.val,hx⟩ σ,literal_eq (by omega)]

include hb in
theorem signed_borel (i : ℕ) :
    BorelValue F i (fun j => r i ((hb i).choose j)) := by
  have hs : Real.sqrt |(NumberField.discr F : ℝ)| ≠ 0 :=
    (Real.sqrt_pos_of_pos (abs_pos.mpr (Int.cast_ne_zero.mpr (NumberField.discr_ne_zero F)))).ne'
  exact (Zagier.absolute_iff_signed _ _ _ _ hs).mp
    ⟨_,(BBDR.borel_nondegenerate F i (r i) (hb i)).1,(hb i).choose_spec.choose_spec⟩

include hp hb in
theorem volume_on_edge (i : ℕ) (ha : a (i+2) ≠ 0) :
    PrimitiveVolume F i (rescale F a (rawCoordinates F E R H)) := by
  apply volume_from_borel F i a (rawCoordinates F E R H)
    ((hb i).choose.map (equivalence F E R i).symm) _ _ (signed_borel F E r hb i)
  obtain ⟨u,hu,hprop⟩ := hp i
  refine ⟨ha,u,hu,fun j => ?_⟩
  funext σ
  rw [Basis.map_apply,raw_edge,hprop]
  rfl

include hl hp hb in
theorem local_at_bound (i : ℕ) (η : ℝ) (hη : 0 < η) :
    (∃ ε, ε ≤ η ∧ Claim F i ε) ∧ LocalFormula F E R i η := by
  obtain ⟨ε,hε,hle,hv⟩ := common_neighborhood F E R a H hl i η hη
  have bound := rank_from_citations F i (comparison F E R (borelRank_of_volume F E r hb) i)
  have hperiod := recover_periods F i ε hε _ hv (fun j hj => Or.inl (bound j hj))
  obtain ⟨hc,v,hw,hs,hd,hz,b,hb'⟩ := local_joint F i ε _ hperiod hε
    (volume_on_edge F E R a H r hp hb i (hl i).1)
  refine ⟨⟨ε,hle,hc⟩,fun j => ⟨v j,hw j⟩,?_,hd,hz,b.map (equivalence F E R i),?_⟩
  · intro j x hx σ
    exact (hs j x hx σ).trans_le (min_le_min hle le_rfl)
  intro j
  rw [Basis.map_apply,← inverse_realizes_edge,LinearEquiv.symm_apply_apply,(hb' j).1]

include hl hp hb in
theorem both_from_local_comparison (η : ℝ) (hη : 0 < η) :
    DepthAtAllWeights F η ∧ ∀ i, LocalFormula F E R i η := by
  have ht := fun i => local_at_bound F E R a H r hl hp hb i η hη
  exact ⟨depth_of_shrinking F η (fun i => (ht i).1),fun i => (ht i).2⟩

end GoncharovCut.Presentation.Spec.EdgeRealization
open GoncharovCut.Presentation.Spec.EdgeRealization
#print axioms common_neighborhood
#print axioms signed_borel
#print axioms volume_on_edge
#print axioms local_at_bound
#print axioms both_from_local_comparison
