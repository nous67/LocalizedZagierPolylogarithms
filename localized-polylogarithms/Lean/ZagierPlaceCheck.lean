import ZagierPrimitiveQuotient
import ZagierRegulator

/-!
# Recovering the full regulator vector from one coordinate per place

At every embedding use ordinary real or imaginary coordinates on the
real line R(m−1) inside C. This converts conjugation to a parity sign.
The projection is injective on those vectors and preserves the zero
condition on period sums. The same projection preserves independence.
-/
noncomputable section
open NumberField PeriodCriterion ZagierIntegral
open scoped Classical
namespace BBDR
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 210000
set_option maxRecDepth 3900

variable (F : Type) [Field F] (i : ℕ)

abbrev All := (F →+* ℂ) → ℝ

def Parity (v : All F) : Prop :=
  ∀ φ, v (ComplexEmbedding.conjugate φ) = (-1:ℝ)^((i+2)+1) * v φ

def project : All F →ₗ[ℝ] Reg F i where
  toFun v p := v p.val.embedding
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem project_zero (v : All F) (hv : Parity F i v)
    (hp : project F i v = 0) : v = 0 := by
  funext φ
  change v φ = 0
  by_cases h : Even (i+2) → (InfinitePlace.mk φ).IsComplex
  · have he : v (InfinitePlace.mk φ).embedding = 0 :=
      congrFun hp ⟨InfinitePlace.mk φ,h⟩
    rcases InfinitePlace.embedding_mk_eq φ with heq | heq
    · rwa [heq] at he
    · rw [heq,hv] at he
      exact (mul_eq_zero.mp he).resolve_left (by positivity)
  · push_neg at h
    have hre := InfinitePlace.not_isComplex_iff_isReal.mp h.2
    have hc := ComplexEmbedding.isReal_iff.mp (InfinitePlace.isReal_mk_iff.mp hre)
    have hh := hv φ
    rw [hc,pow_succ,h.1.neg_one_pow] at hh
    linarith

def allPeriods : FormalZ F →+ All F :=
  (Finsupp.linearCombination ℤ (fun a : Args F => fun φ : F →+* ℂ =>
    globalPeriod (i+2) (φ a.val))).toAddMonoidHom

theorem period_parity (z : FormalZ F) : Parity F i (allPeriods F i z) := by
  intro φ
  simp only [allPeriods,LinearMap.toAddMonoidHom_coe,Finsupp.linearCombination_apply,
    Finsupp.sum,Finset.sum_apply,Pi.smul_apply,ComplexEmbedding.conjugate_coe_eq,
    globalPeriod_conj,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  simp only [zsmul_eq_mul]
  ring

theorem project_periods (z : FormalZ F) :
    project F i (allPeriods F i z) = sumPeriods F (globalValues F) i z := by
  funext p
  simp only [project,LinearMap.coe_mk,AddHom.coe_mk,allPeriods,sumPeriods,
    LinearMap.toAddMonoidHom_coe,Finsupp.linearCombination_apply,Finsupp.sum,
    Finset.sum_apply,Pi.smul_apply,globalValues]

theorem period_zero_iff (z : FormalZ F) :
    allPeriods F i z = 0 ↔ sumPeriods F (globalValues F) i z = 0 := by
  rw [← project_periods]
  exact ⟨fun h => by rw [h,map_zero], project_zero F i _ (period_parity F i z)⟩

theorem zero_class_iff (z : Cycle F i) :
    mk F i z = 0 ↔ allPeriods F i z.val = 0 :=
  (mk_eq_zero_iff F i z).trans (period_zero_iff F i z.val).symm

variable [NumberField F]

theorem project_independent (v : Place F (i+2) → All F) (hv : ∀ j, Parity F i (v j))
    (h : LinearIndependent ℝ v) :
    (basis F i).det (fun j => project F i (v j)) ≠ 0 := by
  have hi : LinearIndependent ℝ (fun j => project F i (v j)) := by
    refine Fintype.linearIndependent_iff.mpr ?_
    intro g hg
    apply Fintype.linearIndependent_iff.mp h g
    apply project_zero F i
    · intro φ
      simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [hv j φ,mul_left_comm]
    · simpa only [map_sum,map_smul] using hg
  have hs := hi.span_eq_top_of_card_eq_finrank' (Module.finrank_eq_card_basis (basis F i)).symm
  exact ((basis F i).is_basis_iff_det.mp ⟨hi,hs⟩).ne_zero

end BBDR
#print axioms BBDR.project_zero
#print axioms BBDR.period_parity
#print axioms BBDR.project_periods
#print axioms BBDR.period_zero_iff
#print axioms BBDR.zero_class_iff
#print axioms BBDR.project_independent
