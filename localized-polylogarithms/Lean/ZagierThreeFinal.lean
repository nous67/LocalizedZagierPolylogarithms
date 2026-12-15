import ZagierThreeReal
import ZagierThreeValue
import GoncharovLocalJoint

/-!
# A localized classical zeta determinant in weight three over the rationals

The integral cycle and its positive period determinant use the same
argument 1/2 at every radius. No comparison with algebraic K-theory
is needed for the special value. If the named regulator is supplied
in this single weight then its image rank, basis and even the required
volume equality follow from that explicit cycle.
-/
noncomputable section
open scoped Classical
open NumberField PeriodCriterion ZagierIntegral GoncharovCut.Presentation.Spec
namespace ZagierThree
set_option maxHeartbeats 3600000
set_option synthInstance.maxHeartbeats 430000
set_option synthInstance.maxSize 900
set_option maxRecDepth 4000

theorem midpoint_value : D (1/2) = 7/8 * (riemannZeta 3).re := half_value three_term

theorem localized_three (η : ℝ) (hη : 0 < η) :
    sumBoundary ℚ (globalValues ℚ) 1 witness = 0 ∧ Supported ℚ η witness ∧
    0 < (basis ℚ 1).det (fun _ => classicalColumn ℚ 1 witness) ∧
    dedekindZeta ℚ (↑(1+2:ℕ)) =
      ((((8/7:ℚ):ℝ) * PeriodCriterion.scale ℚ (1+2) *
        (basis ℚ 1).det (fun _ => classicalColumn ℚ 1 witness) : ℝ) : ℂ) :=
  ⟨half_cycle,half_support hη,half_det_pos three_term,half_zeta three_term⟩

theorem reference_volume (R : BBDR.Input ℚ 1) : R.volume ℚ 1 := by
  apply (volume_iff_value ℚ 1 1 (fun _ => witness) R (fun _ => half_cycle)
    (fun _ => half_support one_pos) (half_det_pos three_term).ne').mpr
  exact ⟨8/7,by norm_num,half_zeta three_term⟩

theorem named_map (R : BBDR.Input ℚ 1) (η : ℝ) (hη : 0 < η) :
    BBDR.Manuscript ℚ 1 R η :=
  BBDR.manuscript_of_columns ℚ 1 R η (fun _ => witness)
    (fun _ => half_cycle) (fun _ => half_support hη) (half_det_pos three_term).ne'
    ⟨8/7,by norm_num,half_zeta three_term⟩

theorem rational_even (i : ℕ) (he : Even (i+2)) (η : ℝ) :
    ∃ w : Place ℚ (i+2) → FormalZ ℚ, (∀ j, sumBoundary ℚ (globalValues ℚ) i (w j) = 0) ∧
      (∀ j, Supported ℚ η (w j)) ∧
      (basis ℚ i).det (fun j => classicalColumn ℚ i (w j)) ≠ 0 ∧ ValueAt ℚ i w := by
  letI := ZagierComparison.totally_real_places ℚ (i+2) he
  obtain ⟨hw,hd,hz⟩ := ZagierRoots.rational_determinant i
  exact ⟨fun _ => ZagierRoots.witness,hw,fun j => isEmptyElim j,hd,hz⟩

end ZagierThree
#print axioms ZagierThree.midpoint_value
#print axioms ZagierThree.localized_three
#print axioms ZagierThree.reference_volume
#print axioms ZagierThree.named_map
#print axioms ZagierThree.rational_even
