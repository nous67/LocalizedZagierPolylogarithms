import ZagierThreeFinal

/-!
# The weight-three midpoint cycle over any number field

The lower symbol has an alternating boundary with equal entries and
zero Bloch–Wigner value at every embedding. The integral cycle therefore
persists over the field, even in the presence of complex places.
-/
noncomputable section
open NumberField PeriodCriterion ZagierIntegral
open scoped Classical
namespace ZagierGaussian
set_option maxHeartbeats 3300000
set_option synthInstance.maxHeartbeats 360000
set_option synthInstance.maxSize 820
set_option maxRecDepth 3900

variable (K : Type) [Field K] [NumberField K]

def mid : FormalZ K := Finsupp.single ⟨1/2,by norm_num⟩ 1

theorem mid_lower : s K (globalValues K) 0 (1/2) = 0 := by
  apply ZagierIntegral.inj K (globalValues K) 0
  · rw [δ_two K (globalValues K) _ (by norm_num),bot,
      show (1 - 1/2 : K) = 1/2 by norm_num]
    exact (exteriorPower.ιMulti ℤ 2).map_eq_zero_of_eq _ (i := 0) (j := 1) rfl (by decide)
  · rw [π_symbol K (globalValues K) 0 _ (by norm_num)]
    funext σ
    change globalPeriod 2 (σ.val.embedding (1/2)) = 0
    rw [map_div₀,map_one,map_ofNat]
    have h := globalPeriod_conj 2 (1/2)
    rw [map_div₀,map_one,map_ofNat] at h
    norm_num at h
    linarith

theorem mid_cycle : sumBoundary K (globalValues K) 1 (mid K) = 0 := by
  rw [sumBoundary_eq,mid,realize_single]
  change δ K (globalValues K) 1 (s K (globalValues K) 1 (1/2)) = 0
  rw [δ_succ K (globalValues K) 0 (1/2) (by norm_num),mid_lower,TensorProduct.zero_tmul]

theorem mid_support (η : ℝ) (hη : 0 < η) : Supported K η (mid K) := by
  apply supported_single
  intro σ
  simp only [map_div₀,map_one,map_ofNat,sub_self,norm_zero]
  exact lt_min hη (by norm_num)

theorem mid_column (σ : Place K 3) :
    classicalColumn K 1 (mid K) σ = 7/8 * (riemannZeta 3).re := by
  rw [classicalColumn,mid,Finsupp.support_single_ne_zero _ one_ne_zero,
    Finset.sum_singleton,Finsupp.single_eq_same,one_smul]
  change zagier 3 (σ.val.embedding (1/2)) = _
  rw [← ZagierThree.midpoint_value,ZagierThree.D,Complex.ofReal_div,Complex.ofReal_one,
    Complex.ofReal_ofNat,map_div₀,map_one,map_ofNat,
    globalPeriod_closed 3 (by norm_num : ‖(1/2 : ℂ)‖ ≤ 1)]

theorem mid_det (hcard : Fintype.card (Place K 3) = 1) :
    (basis K 1).det (fun _ => classicalColumn K 1 (mid K)) = 7/8 * (riemannZeta 3).re := by
  obtain ⟨σ,_⟩ := Fintype.card_eq_one_iff.mp hcard
  rw [Module.Basis.det_apply,Matrix.det_eq_elem_of_card_eq_one hcard σ,Module.Basis.toMatrix_apply]
  simpa only [basis,Pi.basisFun_repr] using mid_column K σ

theorem mid_det_pos (hcard : Fintype.card (Place K 3) = 1) :
    0 < (basis K 1).det (fun _ => classicalColumn K 1 (mid K)) := by
  rw [mid_det K hcard]
  have hz := zeta_nat_re_pos (by decide : 1 < (3:ℕ))
  norm_num at hz
  exact mul_pos (by norm_num) hz

end ZagierGaussian
#print axioms ZagierGaussian.mid_cycle
#print axioms ZagierGaussian.mid_support
#print axioms ZagierGaussian.mid_column
#print axioms ZagierGaussian.mid_det
#print axioms ZagierGaussian.mid_det_pos
