import ZagierGlobalVolume
import GaussianTwo
import GaussianThree
import GaussianEven
import ZagierRationalField
import ZagierRationalZeta

/-!
# Integral classical determinants in all weights for the Gaussian field

One root of unity suffices. In even weight take the fourth root whose
image at the selected place is i. In odd weight take −1. The coefficients
4 and 2 annihilate the integral boundary. These particular representatives
do not have the midpoint support used in the localized assertions.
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

theorem natural_factor (m : ℕ) (hm : 2 ≤ m) :
    dedekindZeta K m = riemannZeta m * LSeries (fun n : ℕ => (ZMod.χ₄ n : ℂ)) m :=
  factorization K (by rw [Complex.natCast_re]; exact_mod_cast (show 1 < m by omega))

theorem even_factor (m : ℕ) (hm : 2 ≤ m) (he : Even m) :
    ∃ q : ℚ, q ≠ 0 ∧ dedekindZeta K m =
      (((q:ℝ) * PeriodCriterion.scale K m * (4 * globalPeriod m Complex.I) : ℝ) : ℂ) := by
  obtain ⟨q,hq,hz⟩ := ZagierRationalField.even_complex_value m hm he
  rw [ZagierRationalField.dedekind_nat m hm] at hz
  refine ⟨q/2,div_ne_zero hq (by norm_num),?_⟩
  rw [natural_factor K m hm,hz,character_even m hm he,scale_all]
  push_cast
  ring

theorem odd_factor (m : ℕ) (hm : 2 ≤ m) (ho : Odd m) :
    ∃ q : ℚ, q ≠ 0 ∧ dedekindZeta K m =
      (((q:ℝ) * PeriodCriterion.scale K m * (2 * globalPeriod m (-1)) : ℝ) : ℂ) := by
  obtain ⟨q,hq,hz⟩ := zeta_period_scalar (show 1 < m by omega) ho
  obtain ⟨c,hc,hl⟩ := character_odd m hm ho
  refine ⟨q*c,mul_ne_zero hq hc,?_⟩
  rw [natural_factor K m hm,hz,hl,scale_all]
  push_cast
  ring

theorem root_column (i : ℕ) (a : Args K) (t : ℕ) (ht : t ≠ 0) (z : ℂ) (hz : ‖z‖ = 1)
    (ha : ∀ v : Place K (i+2), v.val.embedding a.val = z) :
    let w : FormalZ K := Finsupp.single a (t:ℤ)
    sumPeriods K (globalValues K) i w = classicalColumn K i w ∧
    (basis K i).det (fun _ => classicalColumn K i w) = (t:ℝ) * globalPeriod (i+2) z := by
  intro w
  have hc (v : Place K (i+2)) : classicalColumn K i w v = (t:ℝ) * globalPeriod (i+2) z := by
    dsimp only [w]
    rw [classicalColumn,
      Finsupp.support_single_ne_zero _ (Int.natCast_ne_zero.mpr ht),Finset.sum_singleton,
      Finsupp.single_eq_same]
    change (t:ℤ) • zagier (i+2) (v.val.embedding a.val) = _
    rw [ha,globalPeriod_closed _ hz.le,natCast_zsmul,nsmul_eq_mul]
  constructor
  · funext v
    rw [hc]
    simp only [w,sumPeriods,LinearMap.toAddMonoidHom_coe,Finsupp.linearCombination_single]
    change (t:ℤ) • globalPeriod (i+2) (v.val.embedding a.val) = _
    rw [ha,natCast_zsmul,nsmul_eq_mul]
  · obtain ⟨v,_⟩ := Fintype.card_eq_one_iff.mp (card_all K (i+2))
    rw [Module.Basis.det_apply,Matrix.det_eq_elem_of_card_eq_one (card_all K (i+2)) v,
      Module.Basis.toMatrix_apply]
    exact hc v

theorem all_weights (i : ℕ) :
    ∃ w : Place K (i+2) → FormalZ K,
      (∀ j, sumBoundary K (globalValues K) i (w j) = 0) ∧
      (∀ j, sumPeriods K (globalValues K) i (w j) = classicalColumn K i (w j)) ∧
      (basis K i).det (fun j => classicalColumn K i (w j)) ≠ 0 ∧ ValueAt K i w := by
  have hm : 2 ≤ i+2 := by omega
  by_cases he : Even (i+2)
  · obtain ⟨a,ha,hv⟩ := fourth K (i+2)
    obtain ⟨hu,hd⟩ := root_column K i a 4 (by decide) Complex.I Complex.norm_I hv
    refine ⟨fun _ => Finsupp.single a ((4:ℕ):ℤ),
      fun _ => ZagierRoots.torsion (globalValues K) i a 4 ha,fun _ => hu,?_,?_⟩
    · dsimp only
      rw [hd]
      exact mul_ne_zero (by norm_num) (even_ne _ hm he)
    · unfold ValueAt
      dsimp only
      rw [hd]
      simpa only [Nat.cast_ofNat] using even_factor K _ hm he
  · have ho := Nat.not_even_iff_odd.mp he
    let a : Args K := ⟨-1,by norm_num⟩
    obtain ⟨hu,hd⟩ := root_column K i a 2 (by decide) (-1) (by simp)
      (fun v => by simp [a])
    refine ⟨fun _ => Finsupp.single a ((2:ℕ):ℤ),
      fun _ => ZagierRoots.torsion (globalValues K) i a 2 (by norm_num [a]),fun _ => hu,?_,?_⟩
    · dsimp only
      rw [hd]
      exact mul_ne_zero (by norm_num) (globalPeriod_neg_one_ne_zero (by omega) ho)
    · unfold ValueAt
      dsimp only
      rw [hd]
      simpa only [Nat.cast_ofNat] using odd_factor K _ hm ho

theorem all_volume (i : ℕ) (R : BBDR.Input K i) : R.volume K i := by
  obtain ⟨w,hw,hu,hd,q,hq,hz⟩ := all_weights K i
  exact volume_unit K i w R hw hu hd q hq hz

theorem named_gaussian (i : ℕ) (η : ℝ) (hη : 0 < η) (R : BBDR.Input K i)
    (lower : ∀ j, j < i → Nonempty (BBDR.Input K j)) : BBDR.Manuscript K i R η :=
  BBDR.manuscript K i R η hη lower (all_volume K i R)

theorem named_rational (i : ℕ) (η : ℝ) (hη : 0 < η) (R : BBDR.Input ℚ i)
    (lower : ∀ j, j < i → Nonempty (BBDR.Input ℚ j)) : BBDR.Manuscript ℚ i R η := by
  obtain ⟨hw,hd,q,hq,hz⟩ := ZagierRoots.rational_determinant i
  have he : sumPeriods ℚ (globalValues ℚ) i ZagierRoots.witness =
      classicalColumn ℚ i ZagierRoots.witness := by
    funext v
    rw [ZagierRoots.column]
    simp only [ZagierRoots.witness,sumPeriods,LinearMap.toAddMonoidHom_coe,
      Finsupp.linearCombination_single]
    change (2:ℤ) • globalPeriod (i+2) (v.val.embedding (-1)) = _
    simp [two_mul]
  exact BBDR.manuscript ℚ i R η hη lower
    (volume_unit ℚ i (fun _ => ZagierRoots.witness) R hw (fun _ => he) hd q hq hz)

end ZagierGaussian
#print axioms ZagierGaussian.all_volume
#print axioms ZagierGaussian.named_gaussian
#print axioms ZagierGaussian.named_rational
#print axioms ZagierGaussian.natural_factor
#print axioms ZagierGaussian.even_factor
#print axioms ZagierGaussian.odd_factor
#print axioms ZagierGaussian.root_column
#print axioms ZagierGaussian.all_weights
