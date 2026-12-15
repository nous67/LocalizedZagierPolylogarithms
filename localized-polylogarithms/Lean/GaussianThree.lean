import GaussianInvariants
import GaussianFactor
import GaussianOdd
import GaussianMidpoint

/-!
# The localized determinant for the fourth cyclotomic field in weight three

The unique column is the integral cycle [1/2]. The exact multiplier
relating its scaled period to the Dedekind zeta value is 1/14.
-/
noncomputable section
open scoped Classical
open NumberField
namespace ZagierGaussian
set_option maxHeartbeats 3700000
set_option synthInstance.maxHeartbeats 410000
set_option synthInstance.maxSize 860
set_option maxRecDepth 4000

variable (K : Type) [Field K] [NumberField K] [IsCyclotomicExtension {4} ℚ K]

open PeriodCriterion ZagierIntegral GoncharovCut.Presentation.Spec

theorem gaussian_three : dedekindZeta K 3 = riemannZeta 3 * ((Real.pi:ℂ)^3/32) := by
  rw [factorization K (by norm_num : 1 < (3:ℂ).re),character_three]

theorem localized_three (η : ℝ) (hη : 0 < η) :
    sumBoundary K (globalValues K) 1 (mid K) = 0 ∧ Supported K η (mid K) ∧
    0 < (basis K 1).det (fun _ => classicalColumn K 1 (mid K)) ∧
    dedekindZeta K (↑(1+2:ℕ)) =
      ((((1/14:ℚ):ℝ) * PeriodCriterion.scale K (1+2) *
        (basis K 1).det (fun _ => classicalColumn K 1 (mid K)) : ℝ) : ℂ) := by
  have hc := card_all K 3
  refine ⟨mid_cycle K,mid_support K η hη,mid_det_pos K hc,?_⟩
  have hζ : ((riemannZeta 3).re : ℂ) = riemannZeta 3 := by
    have h := zeta_nat_real_series (show 1 < (3:ℕ) by decide)
    norm_num at h
    rw [h,Complex.ofReal_re]
  rw [mid_det K hc,scale_all,show 1+2 = (3:ℕ) by decide,show ((3:ℕ):ℂ) = 3 by norm_num,
    gaussian_three]
  push_cast
  rw [hζ]
  ring

theorem localized_three_named (η : ℝ) (hη : 0 < η) (R : BBDR.Input K 1) :
    BBDR.Manuscript K 1 R η := by
  obtain ⟨hz,hs,hd,he⟩ := localized_three K η hη
  exact BBDR.manuscript_of_columns K 1 R η (fun _ => mid K)
    (fun _ => hz) (fun _ => hs) hd.ne' ⟨1/14,by norm_num,he⟩

theorem three_volume (R : BBDR.Input K 1) : R.volume K 1 := by
  obtain ⟨hz,hs,hd,he⟩ := localized_three K 1 one_pos
  exact (volume_iff_value K 1 1 (fun _ => mid K) R (fun _ => hz) (fun _ => hs)
    hd.ne').mpr ⟨1/14,by norm_num,he⟩

end ZagierGaussian
#print axioms ZagierGaussian.gaussian_three
#print axioms ZagierGaussian.localized_three
#print axioms ZagierGaussian.localized_three_named
#print axioms ZagierGaussian.three_volume
