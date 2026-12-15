import ZagierRank

/-!
# A concrete choice of periods on all arguments

Inside the unit disc use the Bernoulli-corrected series. On the unit
circle only the absolutely convergent top series matters in weights at
least two. Outside the disc use inversion with the sign of equation (4.3)
in Besser, Buckingham, de Jeu and Roblot, arXiv:0707.3682.

These lemmas establish identities of the defined functions. Identification
with the Beilinson regulator remains a separate comparison.
-/
noncomputable section
open NumberField PeriodCriterion
open scoped ComplexConjugate
namespace ZagierIntegral

def globalPeriod (m : ℕ) (z : ℂ) : ℝ :=
  if ‖z‖ ≤ 1 then zagier m z else (-1 : ℝ)^(m+1) * zagier m z⁻¹

theorem globalPeriod_closed (m : ℕ) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    globalPeriod m z = zagier m z := if_pos hz

theorem globalPeriod_outside (m : ℕ) {z : ℂ} (hz : 1 < ‖z‖) :
    globalPeriod m z = (-1 : ℝ)^(m+1) * zagier m z⁻¹ := if_neg hz.not_ge

theorem unit_summable {m : ℕ} (hm : 1 < m) {z : ℂ} (hz : ‖z‖ = 1) :
    Summable (fun n => ‖term m z n‖) := by
  simpa only [term,norm_div,norm_pow,hz,one_pow,Complex.norm_natCast] using
    (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr hm)

theorem globalPeriod_unit {m : ℕ} (hm : 1 < m) {z : ℂ} (hz : ‖z‖ = 1) :
    globalPeriod m z = component m (polylog m z) := by
  rw [globalPeriod_closed m hz.le,zagier,
      Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr (by omega))]
  · simp [correction_eq]
  intro j _ hj
  simp [correction_eq,hz,zero_pow hj]

theorem globalPeriod_unit_series {m : ℕ} (hm : 1 < m) {z : ℂ} (hz : ‖z‖ = 1) :
    HasSum (fun n => component m (term m z n)) (globalPeriod m z) := by
  rw [globalPeriod_unit hm hz]
  have hs : HasSum (term m z) (polylog m z) := (unit_summable hm hz).of_norm.hasSum
  by_cases he : Even m
  · simpa only [component,if_pos he] using Complex.hasSum_im hs
  · simpa only [component,if_neg he] using Complex.hasSum_re hs

private theorem component_conj (m : ℕ) (z : ℂ) :
    component m (conj z) = (-1 : ℝ)^(m+1) * component m z := by
  by_cases he : Even m <;> simp [component,pow_succ,neg_one_pow_eq_ite,he]

private theorem zagier_conj (m : ℕ) (z : ℂ) :
    zagier m (conj z) = (-1 : ℝ)^(m+1) * zagier m z := by
  rw [zagier,zagier,← component_conj]
  congr 1
  simp [map_sum,correction_eq,polylog,Complex.conj_tsum,term, map_ofNat]

theorem globalPeriod_conj (m : ℕ) (z : ℂ) :
    globalPeriod m (conj z) = (-1 : ℝ)^(m+1) * globalPeriod m z := by
  simp only [globalPeriod,Complex.norm_conj,← map_inv₀,zagier_conj]
  split <;> rfl

theorem globalPeriod_inv (m : ℕ) (z : ℂ) :
    globalPeriod m z⁻¹ = (-1 : ℝ)^(m+1) * globalPeriod m z := by
  by_cases hz : z = 0
  · subst z
    simp [globalPeriod,zagier,component,polylog,term]
  rcases lt_trichotomy ‖z‖ 1 with h|h|h
  · have hi : 1 < ‖z⁻¹‖ := by rwa [norm_inv,one_lt_inv₀ (norm_pos_iff.mpr hz)]
    rw [globalPeriod_outside m hi,inv_inv,globalPeriod_closed m h.le]
  · rw [Complex.inv_eq_conj h,globalPeriod_conj]
  · have hi : ‖z⁻¹‖ < 1 := by rw [norm_inv]; exact inv_lt_one_of_one_lt₀ h
    rw [globalPeriod_closed m hi.le,globalPeriod_outside m h,← mul_assoc,← mul_pow]
    simp

theorem globalPeriod_inversion (m : ℕ) (z : ℂ) :
    globalPeriod m z = (-1 : ℝ)^(m+1) * globalPeriod m z⁻¹ := by
  simpa only [inv_inv] using globalPeriod_inv m z⁻¹

variable (F : Type) [Field F]

def globalValues : Values F := fun j a σ => globalPeriod (j+2) (σ.val.embedding a)

theorem global_agrees (i : ℕ) (η : ℝ) : Agrees F (globalValues F) i η := by
  intro j _ a ha
  funext σ
  apply globalPeriod_closed
  have hp := (abs_lt.mp (lt_of_le_of_lt
    (abs_norm_sub_norm_le (σ.val.embedding a) (1/2 : ℂ)) (ha σ.val))).2
  rw [show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num] at hp
  linarith [min_le_right η (1/4)]

end ZagierIntegral
#print axioms ZagierIntegral.unit_summable
#print axioms ZagierIntegral.globalPeriod_unit
#print axioms ZagierIntegral.globalPeriod_unit_series
#print axioms ZagierIntegral.globalPeriod_conj
#print axioms ZagierIntegral.globalPeriod_inv
#print axioms ZagierIntegral.globalPeriod_inversion
#print axioms ZagierIntegral.global_agrees
