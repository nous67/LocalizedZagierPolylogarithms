import ZagierThreeBasic
import ZagierRationalDeterminant
import ZagierFlatCheck

/-!
# The localized weight-three determinant over the rational field

On the unit circle the corrected periods at 1 and -1 are the ordinary
and alternating zeta series. The three-term equation therefore evaluates
the period at 1/2. The integral coefficient of this single symbol is one.
-/
noncomputable section
open NumberField PeriodCriterion ZagierIntegral
open scoped Classical
namespace ZagierThree
set_option maxHeartbeats 3400000
set_option synthInstance.maxHeartbeats 340000
set_option maxRecDepth 3800

theorem D_one_zeta : D 1 = (riemannZeta 3).re := by
  have hz : HasSum (fun n : ℕ => 1 / (n:ℝ)^3) (riemannZeta (↑(3:ℕ))).re := by
    rw [zeta_nat_real_series (by decide : 1 < (3:ℕ)),Complex.ofReal_re]
    exact (Real.summable_one_div_nat_pow.mpr (by decide : 1 < (3:ℕ))).hasSum
  have ht := (hasSum_nat_add_iff' 1).mpr hz
  norm_num [Finset.sum_range_one] at ht
  rw [D,Complex.ofReal_one]
  apply (globalPeriod_unit_series (by decide : 1 < (3:ℕ)) (norm_one (α := ℂ))).unique
  refine ht.congr_fun fun n => ?_
  have hr : (((n+1:ℕ):ℂ)^3) = ((((n+1:ℕ):ℝ)^3 : ℝ):ℂ) := by push_cast; rfl
  rw [term,one_pow,component,if_neg (by decide : ¬ Even (3:ℕ)),hr,
    ← Complex.ofReal_one,← Complex.ofReal_div,Complex.ofReal_re]
  norm_num

theorem D_neg_one_zeta : D (-1) = -(3/4) * (riemannZeta 3).re := by
  rw [D,Complex.ofReal_neg,Complex.ofReal_one,
    globalPeriod_neg_one (by decide : 1 < (3:ℕ)) (by decide)]
  norm_num

variable (h : 2 * D (1/2) + D (-1) = D 1)

include h in
theorem half_value : D (1/2) = 7/8 * (riemannZeta 3).re := by
  rw [D_one_zeta,D_neg_one_zeta] at h
  linarith

def midpoint : Args ℚ := ⟨1/2,by norm_num⟩
def witness : FormalZ ℚ := Finsupp.single midpoint 1

theorem half_cycle : sumBoundary ℚ (globalValues ℚ) 1 witness = 0 := by
  rw [sumBoundary_eq,witness,realize_single]
  exact ZagierFlatCheck.half_primitive

theorem half_support {η : ℝ} (hη : 0 < η) :
    ∀ x ∈ witness.support, region ℚ η x.val := by
  rw [witness,Finsupp.support_single_ne_zero _ one_ne_zero]
  intro x hx
  obtain rfl := Finset.mem_singleton.mp hx
  intro p
  simp only [midpoint,map_div₀,map_one,map_ofNat,sub_self,norm_zero]
  exact lt_min hη (by norm_num)

theorem half_column (p : Place ℚ 3) : classicalColumn ℚ 1 witness p = D (1/2) := by
  rw [classicalColumn,witness,Finsupp.support_single_ne_zero _ one_ne_zero,
    Finset.sum_singleton,Finsupp.single_eq_same,one_smul]
  change zagier 3 (p.val.embedding (1/2)) = _
  rw [D,Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_ofNat,map_div₀,map_one,map_ofNat,
    globalPeriod_closed 3 (by norm_num : ‖(1/2 : ℂ)‖ ≤ 1)]

theorem half_det : (basis ℚ 1).det (fun _ => classicalColumn ℚ 1 witness) = D (1/2) := by
  have hc : Fintype.card (Place ℚ (1+2)) = 1 := by
    rw [ZagierRationalField.card_places,if_neg (by decide : ¬ Even (1+2:ℕ))]
  obtain ⟨p,_⟩ := Fintype.card_eq_one_iff.mp hc
  rw [Module.Basis.det_apply,Matrix.det_eq_elem_of_card_eq_one hc p,Module.Basis.toMatrix_apply]
  simpa only [basis,Pi.basisFun_repr] using half_column p

include h

theorem half_det_pos : 0 < (basis ℚ 1).det (fun _ => classicalColumn ℚ 1 witness) := by
  rw [half_det,half_value h]
  have hz := zeta_nat_re_pos (by decide : 1 < (3:ℕ))
  norm_num at hz
  exact mul_pos (by norm_num) hz

theorem half_zeta :
    dedekindZeta ℚ (↑(1+2:ℕ)) =
      ((((8/7:ℚ):ℝ) * PeriodCriterion.scale ℚ (1+2) *
        (basis ℚ 1).det (fun _ => classicalColumn ℚ 1 witness) : ℝ) : ℂ) := by
  rw [half_det,half_value h,ZagierRationalField.dedekind_nat _ (by decide),
    ZagierRationalField.scale_odd _ (by decide)]
  change riemannZeta (↑(3:ℕ)) = _
  have hz := zeta_nat_real_series (by decide : 1 < (3:ℕ))
  norm_num at hz ⊢
  rw [hz,Complex.ofReal_re]
  push_cast
  ring

/-- A localized classical determinant with coefficient 8/7 and
the same witness at every positive radius. -/
theorem localized_determinant {η : ℝ} (hη : 0 < η) :
    ∃ w : Place ℚ (1+2) → FormalZ ℚ,
      (∀ j, sumBoundary ℚ (globalValues ℚ) 1 (w j) = 0) ∧
      (∀ j x, x ∈ (w j).support → region ℚ η x.val) ∧
      (basis ℚ 1).det (fun j => classicalColumn ℚ 1 (w j)) ≠ 0 ∧
      ∃ q : ℚ, q ≠ 0 ∧ dedekindZeta ℚ (↑(1+2:ℕ)) =
        (((q:ℝ) * PeriodCriterion.scale ℚ (1+2) *
          (basis ℚ 1).det (fun j => classicalColumn ℚ 1 (w j)) : ℝ) : ℂ) :=
  ⟨fun _ => witness,fun _ => half_cycle,fun _ => half_support hη,(half_det_pos h).ne',
    8/7,by norm_num,half_zeta h⟩

end ZagierThree
#print axioms ZagierThree.D_one_zeta
#print axioms ZagierThree.half_value
#print axioms ZagierThree.half_cycle
#print axioms ZagierThree.half_det_pos
#print axioms ZagierThree.half_zeta
#print axioms ZagierThree.localized_determinant
