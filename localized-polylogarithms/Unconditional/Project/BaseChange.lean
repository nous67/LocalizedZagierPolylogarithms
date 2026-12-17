import SourceZagier

/-!
# Field extensions and the integral recursive boundary

The regulator is reconstructed at all embeddings before restriction of
embeddings. This handles complex places that restrict to a real place.
The boundary is transported on both tensor factors with integer coefficients.
-/

noncomputable section
open NumberField PeriodCriterion ZagierIntegral
open scoped Classical TensorProduct
namespace BBDR.BaseChange
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 250000
set_option maxRecDepth 4400
variable (F L : Type) [Field F] [Field L] [Algebra F L] (i : ℕ)

def pull : All F →ₗ[ℝ] All L where
  toFun x σ := x (σ.comp (algebraMap F L))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def reg : Reg F i →ₗ[ℝ] Reg L i :=
  (project L i).comp ((pull F L).comp (extendPlaces F i))

theorem extend_reg (x : Reg F i) :
    extendPlaces L i (reg F L i x) = pull F L (extendPlaces F i x) := by
  refine extend_project L i (pull F L (extendPlaces F i x)) ?_
  intro σ
  exact extend_parity F i x (σ.comp (algebraMap F L))

theorem reg_injective [Algebra.IsAlgebraic F L] : Function.Injective (reg F L i) := by
  intro x y h
  apply extend_injective F i
  funext σ
  have he := congrArg (extendPlaces L i) h
  rw [extend_reg,extend_reg] at he
  have ht := congrFun he (ComplexEmbedding.lift L σ)
  change extendPlaces F i x ((ComplexEmbedding.lift L σ).comp (algebraMap F L)) =
    extendPlaces F i y ((ComplexEmbedding.lift L σ).comp (algebraMap F L)) at ht
  rwa [ComplexEmbedding.lift_comp_algebraMap] at ht

def arg (a : Args F) : Args L :=
  ⟨algebraMap F L a.val, (map_ne_zero _).mpr a.property.1,
    fun h => a.property.2 ((algebraMap F L).injective (h.trans (map_one _).symm))⟩

def push : FormalZ F →ₗ[ℤ] FormalZ L :=
  Finsupp.linearCombination ℤ (fun a : Args F => Finsupp.single (arg F L a) (1 : ℤ))

theorem push_single (a : Args F) : push F L (Finsupp.single a 1) =
    Finsupp.single (arg F L a) 1 := by simp [push,Finsupp.linearCombination_single]

theorem all_push (z : FormalZ F) :
    allPeriods L i (push F L z) = pull F L (allPeriods F i z) := by
  have hs (x : Args L) : allPeriods L i (Finsupp.single x 1) =
      fun σ : L →+* ℂ => globalPeriod (i+2) (σ x.val) := by
    simp [allPeriods,Finsupp.linearCombination_single]
  simp only [push,Finsupp.linearCombination_apply,Finsupp.sum,map_sum,map_zsmul,hs]
  funext σ
  simp only [pull,LinearMap.coe_mk,AddHom.coe_mk,allPeriods,
    LinearMap.toAddMonoidHom_coe,Finsupp.linearCombination_apply,Finsupp.sum,
    Finset.sum_apply,Pi.smul_apply,arg,RingHom.comp_apply]

theorem periods (z : FormalZ F) :
    sumPeriods L (globalValues L) i (push F L z) =
      reg F L i (sumPeriods F (globalValues F) i z) := by
  rw [← project_periods, all_push, reg,LinearMap.comp_apply,LinearMap.comp_apply,extend_periods]

def units : Additive Fˣ →ₗ[ℤ] Additive Lˣ :=
  (MonoidHom.toAdditive (Units.map (algebraMap F L).toMonoidHom)).toIntLinearMap

theorem units_log (x : F) : units F L (logZ F x) = logZ L (algebraMap F L x) := by
  by_cases hx : x = 0
  · simp [hx,logZ,DirectSymbol.logValue]
  · simp only [logZ,DirectSymbol.logValue,dif_pos hx,dif_pos ((map_ne_zero _).mpr hx)]
    have he : Units.map (algebraMap F L).toMonoidHom (Units.mk0 x hx) =
        Units.mk0 (algebraMap F L x) ((map_ne_zero _).mpr hx) := Units.ext rfl
    rw [← he]
    rfl

def Preserves : Prop := ∀ z : FormalZ F,
    sumBoundary F (globalValues F) i z = 0 →
      sumBoundary L (globalValues L) i (push F L z) = 0

theorem on_generators (d : D F (globalValues F) i →ₗ[ℤ] D L (globalValues L) i)
    (hd : ∀ a : Args F, raw L (globalValues L) i (arg F L a).val =
      d (raw F (globalValues F) i a.val)) : Preserves F L i := by
  have hs (x : Args L) : sumBoundary L (globalValues L) i (Finsupp.single x 1) =
      raw L (globalValues L) i x.val := by
    simp [sumBoundary,Finsupp.linearCombination_single]
  intro z hz
  have he : sumBoundary L (globalValues L) i (push F L z) =
      d (sumBoundary F (globalValues F) i z) := by
    simp only [push,Finsupp.linearCombination_apply,Finsupp.sum,map_sum,map_zsmul,hs,hd]
    simp only [sumBoundary,LinearMap.toAddMonoidHom_coe,
      Finsupp.linearCombination_apply,Finsupp.sum,map_sum,map_zsmul]
  rw [he,hz,map_zero]

theorem induce (hd : Preserves F L i) :
    ∃ f : B F (globalValues F) i →+ B L (globalValues L) i,
      ∀ a : Args F, f (s F (globalValues F) i a.val) =
        s L (globalValues L) i (arg F L a).val := by
  let q := (realize F (globalValues F) i).toAddMonoidHom
  let t := ((realize L (globalValues L) i).comp (push F L)).toAddMonoidHom
  have hk : q.ker ≤ t.ker := by
    intro z hz
    change realize F (globalValues F) i z = 0 at hz
    change realize L (globalValues L) i (push F L z) = 0
    apply inj
    · rw [← sumBoundary_eq]
      apply hd
      rw [sumBoundary_eq,hz,map_zero]
    · rw [← sumPeriods_eq,periods,sumPeriods_eq,hz,map_zero,map_zero]
  obtain ⟨u,hu⟩ := (show Function.Surjective q from
    realize_surj F (globalValues F) i).hasRightInverse
  let f := q.liftOfRightInverse u hu ⟨t,hk⟩
  refine ⟨f,fun a => ?_⟩
  have he : f (q (Finsupp.single a 1)) = t (Finsupp.single a 1) :=
    q.liftOfRightInverse_comp_apply u hu ⟨t,hk⟩ _
  simpa only [q,t,LinearMap.toAddMonoidHom_coe,LinearMap.comp_apply,push_single,
    realize_single] using he

theorem preserves : Preserves F L i := by
  induction i with
  | zero =>
    apply on_generators F L 0 (exteriorPower.map 2 (units F L))
    intro a
    change bot L (algebraMap F L a.val) = exteriorPower.map 2 (units F L) (bot F a.val)
    rw [bot,bot,exteriorPower.map_apply_ιMulti]
    congr 1
    funext k
    fin_cases k <;> simp [units_log]
  | succ i ih =>
    obtain ⟨f,hf⟩ := induce F L i ih
    apply on_generators F L (i+1) (TensorProduct.map f.toIntLinearMap (units F L))
    intro a
    change s L (globalValues L) i (arg F L a).val ⊗ₜ[ℤ] logZ L (algebraMap F L a.val) =
      TensorProduct.map f.toIntLinearMap (units F L)
        (s F (globalValues F) i a.val ⊗ₜ[ℤ] logZ F a.val)
    rw [TensorProduct.map_tmul,units_log]
    exact congrArg (fun y => y ⊗ₜ[ℤ] logZ L (algebraMap F L a.val)) (hf a).symm

def cycle (z : Cycle F i) : Cycle L i := ⟨push F L z.val,preserves F L i _ z.property⟩

end BBDR.BaseChange
#print axioms BBDR.BaseChange.reg_injective
#print axioms BBDR.BaseChange.periods
#print axioms BBDR.BaseChange.preserves
