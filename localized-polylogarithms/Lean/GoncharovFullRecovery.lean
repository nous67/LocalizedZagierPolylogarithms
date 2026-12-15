import GoncharovFormalDepth

/-!
# Recovery of all top periods with determinants in strictly lower weights

The corrected columns span each isolated top row. The vanishing lower
coordinates force the differential of a lift to vanish by separation
in lower weights. Exactness of scalar extension then places the lift in
the real extension of the rational full primitive kernel.
-/
noncomputable section
open scoped Classical TensorProduct
open GoncharovPeriod Goncharov GoncharovTensor GoncharovCut DirectSymbol Finset
set_option maxHeartbeats 5900000
set_option synthInstance.maxHeartbeats 460000
set_option synthInstance.maxSize 820
set_option maxRecDepth 3900
namespace GoncharovPeriod

variable {F V : Type} [Field F] [NumberField F] [AddCommGroup V] [Module ℚ V]
    {B : Coalgebra F V} (S : Data B) (i : ℕ)

private def topVector (v : PeriodCriterion.Place F (i+2) → ℝ) : Target F i :=
  ∑ σ, v σ • putTail F i (.inr σ) 0 (DirectSymbol.pure 0 (0 : RealLog F))

private theorem top_mem (v : PeriodCriterion.Place F (i+2) → ℝ) :
    topVector i v ∈ space F i := by
  refine (space F i).sum_mem fun σ _ => (space F i).smul_mem _ ?_
  exact Submodule.subset_span (s:=blocks F i)
    (Or.inr ⟨.inr σ,0,0,by simp [base],by simp [weight],rfl⟩)

private theorem top_row (v : PeriodCriterion.Place F (i+2) → ℝ)
    (σ : PeriodCriterion.Place F (i+2)) :
    (topVector i v).2 (.inr σ) 0 = v σ • DirectSymbol.pure 0 (0 : RealLog F) := by
  simp only [topVector,Prod.snd_sum,Prod.smul_snd,Finset.sum_apply,Pi.smul_apply]
  rw [sum_eq_single_of_mem σ (mem_univ _)]
  · simp only [putTail,LinearMap.comp_apply,LinearMap.inr_apply,LinearMap.single_apply,
      Pi.single_eq_same]
  · intro τ _ ht
    simp [putTail,Ne.symm ht]

private theorem empty_tail_inj {M : Type} [AddCommGroup M] [Module ℝ M] {D : Type}
    [AddCommGroup D] [Module ℝ D] (x : M)
    (h : x ⊗ₜ[ℝ] DirectSymbol.pure 0 (0 : D) = 0) : x = 0 := by
  let s := PiTensorProduct.isEmptyEquiv (R:=ℝ) (s:=fun _ : Fin 0 => D) (Fin 0)
  have he := congrArg (s.toLinearMap.lTensor M) h
  rw [LinearMap.lTensor_tmul,map_zero] at he
  simpa [s,DirectSymbol.pure] using congrArg (TensorProduct.rid ℝ M) he

namespace Data
variable (v : PeriodCriterion.Place F (i+2) → ℝ) (y : ℝ ⊗[ℚ] B.Letters i)
    (hy : S.A i y = topVector i v)
include hy

private theorem top_period : S.period i (component B i i y) = v := by
  funext σ
  have h := S.A_upper i y σ 0
  rw [hy,top_row] at h
  change _ = read (S.period i) _
    (component B i i y ⊗ₜ[ℝ] DirectSymbol.pure 0 (0 : RealLog F)) σ at h
  rw [read_tmul] at h
  simpa [DirectSymbol.pure] using (congrArg
    (PiTensorProduct.isEmptyEquiv (R:=ℝ) (s:=fun _ : Fin 0 => RealLog F) (Fin 0)) h.symm)

private theorem bottom_zero (r : ℕ) (hr : r ≤ i) :
    S.base.rTensor _ (S.T i 0 r y) = 0 := by
  have ht := S.A_bottom i y ⟨r+2,by omega⟩
  rw [hy,if_pos (by dsimp; omega)] at ht
  simpa [topVector,putTail,Prod.fst_sum] using ht.symm

private theorem lower_read (m r : ℕ) (hm : m < i) :
    read (S.period m) _ (S.T i m r y) = 0 := by
  by_cases h : i < m+r
  · rw [T_oversize _ _ _ _ h,map_zero]
  funext σ
  have ht := S.A_lower i y ⟨m,hm⟩ σ ⟨r,by omega⟩
  rw [hy] at ht
  simpa [topVector,putTail,Prod.snd_sum,Finset.sum_apply] using ht.symm

private theorem lower_zero (hreg : ∀ j, j < i → S.Certified j)
    (m r : ℕ) (hm : m < i) (hr : m+r ≤ i) : S.T i m r y = 0 := by
  induction m generalizing r with
  | zero =>
    obtain ⟨H⟩ := (hreg 0 hm).bottom
    exact H.joint _ (S.bottom_zero i v y hy r (by omega)) (S.lower_read i v y hy 0 r hm)
  | succ m ih =>
    obtain ⟨H⟩ := (hreg (m+1) hm).next m (by omega)
    apply H.joint _ _ (S.lower_read i v y hy (m+1) r hm)
    have ht := ih (r+1) (by omega) (by omega)
    rw [T_succ] at ht
    apply (join (U B m) (RealLog F) r).injective
    rw [ht,map_zero]

end Data

namespace RationalData
variable (R : RationalData B)

variable {D : Type} [AddCommGroup D] [Module ℚ D]
    (d : ∀ j : ℕ, ↥(B.K (j+2)) →ₗ[ℚ] D)
    (h₀ : LinearMap.ker R.base = LinearMap.ker (d 0))
    (h₁ : ∀ j, LinearMap.ker (R.step j) = LinearMap.ker (d (j+1)))

include h₀ h₁

private theorem in_kernel (hreg : ∀ j, j < i → R.real.Certified j)
    (v : PeriodCriterion.Place F (i+2) → ℝ) (y : ℝ ⊗[ℚ] B.Letters i)
    (hy : R.real.A i y = topVector i v) :
    Data.component B i i y ∈ LinearMap.range ((LinearMap.ker (d i)).subtype.baseChange ℝ) := by
  cases i with
  | zero =>
    rw [← h₀,show LinearMap.range ((LinearMap.ker R.base).subtype.baseChange ℝ) =
       LinearMap.ker (R.base.baseChange ℝ) from (Module.Flat.ker_lTensor_eq ℝ ℝ R.base).symm]
    apply LinearMap.mem_ker.mpr
    apply (IntegralCycles.realExteriorEquiv (GoncharovCut.Presentation.Full.G F) 2).symm.injective
    rw [map_zero]
    have he := R.real.bottom_zero 0 v y hy 0 le_rfl
    rw [Data.T,LinearMap.comp_apply,LinearMap.flip_apply,TensorProduct.mk_apply,
      LinearMap.rTensor_tmul] at he
    exact empty_tail_inj _ he
  | succ i =>
    rw [← h₁ i,show LinearMap.range ((LinearMap.ker (R.step i)).subtype.baseChange ℝ) =
       LinearMap.ker ((R.step i).baseChange ℝ) from
         (Module.Flat.ker_lTensor_eq ℝ ℝ (R.step i)).symm]
    apply LinearMap.mem_ker.mpr
    apply (TensorProduct.AlgebraTensorModule.distribBaseChange ℚ ℝ
      ↥(B.K (i+2)) (GoncharovCut.Presentation.Full.G F)).injective
    rw [map_zero]
    have he := R.real.lower_zero (i+1) v y hy hreg i 1 (by omega) le_rfl
    rw [Data.T_succ] at he
    have hz := (join (U B i) (RealLog F) 0).injective
      (he.trans (map_zero _).symm)
    rw [Data.T,LinearMap.comp_apply,LinearMap.flip_apply,TensorProduct.mk_apply,
      LinearMap.rTensor_tmul] at hz
    exact empty_tail_inj _ hz

theorem recover (η : ℝ) (hη : 0 < η) (h : R.Formulas i η)
    (hreg : ∀ j, j < i → R.real.Certified j) :
    Function.Surjective (((R.period i).comp (LinearMap.ker (d i)).subtype).liftBaseChange ℝ) := by
  intro v
  have hs : space F i ≤ LinearMap.range (R.real.A i) := by
    rw [← krs_span F i hη]
    apply Submodule.span_le.mpr
    rintro _ ⟨x,rfl⟩
    exact ⟨_,R.real.hcol i η (R.evaluates i η h) x⟩
  obtain ⟨y,hy⟩ := hs (top_mem i v)
  obtain ⟨z,hz⟩ := in_kernel i R d h₀ h₁ hreg v y hy
  refine ⟨z,?_⟩
  have he : ((R.period i).comp (LinearMap.ker (d i)).subtype).liftBaseChange ℝ =
      (R.real.period i).comp ((LinearMap.ker (d i)).subtype.baseChange ℝ) := by
    ext x
    simp [real]
  rw [he,LinearMap.comp_apply,hz]
  exact R.real.top_period i v y hy

end RationalData
end GoncharovPeriod

namespace GoncharovCut.Presentation.Spec
variable (F : Type) [Field F] [NumberField F] (m : ℕ) (η : ℝ)

theorem period_surjective (hη : 0 < η) (p : Periods F)
    (hp : ∀ j, j < m → Det ((fullCut F).comp ((formal F).K (j+2)).subtype) (p j))
    (hs : ∀ j, j ≤ m → ∀ (x : Points F η) (σ : PeriodCriterion.Place F (j+2)),
      p j ((formal F).letter (j+2) (by omega) (asUnit x)) σ =
        normalized (j+2) (σ.val.embedding x.val)) :
    Function.Surjective (((p m).comp
      (LinearMap.ker ((fullCut F).comp ((formal F).K (m+2)).subtype)).subtype).liftBaseChange ℝ) := by
  let R := Full.rationalData (W F) (Arel_le_W F) (compatible F) (fullCut F) p
  have hd : ∀ L, fullCut F (cor (W F) L) = Full.cut (W F) L :=
    Full.descend_cor _ (fullCompatible F)
  have hf : R.Formulas m η :=
    Full.rationalData_formulas (W F) (Arel_le_W F) (compatible F) (fullCut F) hd p m η hs
  refine GoncharovPeriod.RationalData.recover m R
    (fun j => (fullCut F).comp ((formal F).K (j+2)).subtype)
    (Full.baseMap_kernel (W F) (Arel_le_W F) (compatible F) (fullCut F) hd)
    (Full.stepMap_kernel (W F) (Arel_le_W F) (compatible F) (fullCut F) hd) η hη hf ?_
  intro j hj
  apply R.certified
  exact (Full.rationalData_determinants_iff (W F) (Arel_le_W F) (compatible F)
    (fullCut F) hd p j).mpr (fun k hk => hp k (hk.trans_lt hj))

end GoncharovCut.Presentation.Spec
#print axioms GoncharovPeriod.RationalData.recover
#print axioms GoncharovCut.Presentation.Spec.period_surjective
