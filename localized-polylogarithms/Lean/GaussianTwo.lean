import GaussianFactor
import GaussianInvariants
import GaussianCharacter
import GoncharovBlochValue
import ZagierRoots

/-!
# The localized Zagier determinant for the Gaussian field in weight two

Choose the fourth root according to the chosen embedding. The class of
this root is in the rational Bloch group. Its regulator is nonzero, and
its zeta multiplier is exactly 1/3. The integral window construction
multiplies the column by a positive integer and divides the multiplier
by the same integer.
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

open PeriodCriterion ZagierIntegral GoncharovBloch
open GoncharovCut.Presentation GoncharovCut.Presentation.Spec

theorem gaussian_two : dedekindZeta K 2 =
    (((1/3:ℝ) * PeriodCriterion.scale K 2 * globalPeriod 2 Complex.I : ℝ) : ℂ) := by
  rw [factorization K (by norm_num : 1 < (2:ℂ).re),character_value,riemannZeta_two,scale]
  push_cast
  ring

omit [IsCyclotomicExtension {4} ℚ K] in
theorem root_class (a : Args K) (ha : a.val ^ 4 = 1) : symbol K a.val ∈ Bloch K := by
  have hi := integral_class K _ (ZagierRoots.torsion (globalValues K) 0 a 4 ha)
  rw [show Finsupp.single a ((4:ℕ):ℤ) = (4:ℕ) • Finsupp.single a (1:ℤ) by simp,
    map_nsmul,toPre_single,← Nat.cast_smul_eq_nsmul ℚ] at hi
  have h := (Bloch K).smul_mem (((4:ℕ):ℚ)⁻¹) hi
  rwa [inv_smul_smul₀ (by norm_num : ((4:ℕ):ℚ) ≠ 0)] at h

theorem gaussian_bloch : BlochValue K := by
  obtain ⟨a,ha,hσ⟩ := fourth K 2
  let b : Bloch K := ⟨_,root_class K a ha⟩
  have hc := card_all K 2
  obtain ⟨v,_⟩ := Fintype.card_eq_one_iff.mp hc
  have hd : (basis K 0).det (fun _ => GoncharovBloch.period K b.val) =
      globalPeriod 2 Complex.I := by
    rw [Module.Basis.det_apply,Matrix.det_eq_elem_of_card_eq_one hc v,
      Module.Basis.toMatrix_apply]
    change GoncharovBloch.period K (symbol K a.val) v = _
    rw [period_symbol,hσ]
  refine ⟨fun _ => b,?_,1/3,by norm_num,?_⟩
  · rw [hd]; exact I_ne
  · rw [hd]
    simpa using gaussian_two K

theorem localized_two (η : ℝ) (hη : 0 < η) : WindowValue K η :=
  localize_value K η hη (gaussian_bloch K)

theorem localized_two_named (η : ℝ) (hη : 0 < η) (R : BBDR.Input K 0) :
    BBDR.Manuscript K 0 R η :=
  named_two K η hη R (gaussian_bloch K)

theorem two_volume (R : BBDR.Input K 0) : R.volume K 0 := by
  obtain ⟨z,hz,hs,hd,hv⟩ := localized_two K 1 one_pos
  exact (volume_iff_value K 0 1 z R hz hs hd).mpr hv

theorem concrete_two (η : ℝ) (hη : 0 < η) : WindowValue (CyclotomicField 4 ℚ) η :=
  localized_two _ η hη

end ZagierGaussian
#print axioms ZagierGaussian.gaussian_two
#print axioms ZagierGaussian.root_class
#print axioms ZagierGaussian.gaussian_bloch
#print axioms ZagierGaussian.localized_two
#print axioms ZagierGaussian.localized_two_named
#print axioms ZagierGaussian.two_volume
#print axioms ZagierGaussian.concrete_two
