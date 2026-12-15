import ZagierFormal
import ZagierSelect

/-!
# Generation of the primitive group after clearing denominators

Compatibility detects the lift of every primitive element. When the
chosen lifts form a rational basis, the associated integral family
generates up to multiplication by a positive integer that may depend
on the element. The localized determinant yields one such family and
one finite set of permitted arguments for the whole primitive group.
-/
noncomputable section
open NumberField Module PeriodCriterion
open scoped Classical TensorProduct
namespace ZagierIntegral
open ZagierComparison
set_option maxHeartbeats 4600000
set_option synthInstance.maxHeartbeats 310000
set_option maxRecDepth 4100

section Generation
variable {F : Type} [Field F] {v : Values F} {i : ℕ}
    (R : Reference F v i)

theorem Reference.lift_injective : Function.Injective R.lift := by
  intro x y he
  have hz : R.lift (x - y) = 0 := by rw [map_sub,he,sub_self]
  have hr := R.compatibility (x - y)
  rw [hz,TensorProduct.tmul_zero,map_zero] at hr
  have hn : ((i+1).factorial : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.factorial_pos (i+1)).ne'
  apply sub_eq_zero.mp
  exact Subtype.ext (inj F v i _ (x-y).property ((smul_eq_zero.mp hr.symm).resolve_left hn))

variable {I : Type} [Fintype I] (x : I → (δ F v i).ker)
    (b : Basis I ℚ R.K) (hb : ∀ j, b j = R.lift (x j))

include hb in
theorem Reference.generate (y : (δ F v i).ker) :
    ∃ (n : ℤ) (c : I → ℤ), 0 < n ∧ n • y = ∑ j, c j • x j := by
  let L := R.lift.comp (ZagierBasis.combine x)
  have hs : Submodule.span ℚ (Set.range L) = ⊤ := by
    apply top_unique
    rw [← b.span_eq]
    apply Submodule.span_mono
    rintro _ ⟨j,rfl⟩
    refine ⟨Pi.single j 1,?_⟩
    rw [hb]
    exact congrArg R.lift (ZagierBasis.combine_unit x j)
  obtain ⟨m,c,hm,he⟩ := IntegralCycles.clear_coordinates L hs (R.lift y)
  refine ⟨m*m,m • c,mul_self_pos.mpr hm,?_⟩
  apply R.lift_injective
  change R.lift ((m*m) • y) = L (m • c)
  rw [map_zsmul,map_zsmul,he,mul_smul]

include hb in
theorem Reference.combination_injective : Function.Injective (ZagierBasis.combine x) := by
  have coeff (c : I → ℤ) (j : I) :
      b.coord j (R.lift (ZagierBasis.combine x c)) = (c j : ℚ) := by
    change b.coord j (R.lift (∑ i, c i • x i)) = _
    simp only [map_sum,map_zsmul,← hb,Basis.coord_apply,Basis.repr_self]
    simp [Finsupp.single_apply]
  intro c d he
  funext j
  have h : (c j : ℚ) = (d j : ℚ) := by rw [← coeff,← coeff,he]
  exact_mod_cast h

end Generation

variable (F : Type) [Field F] [NumberField F] (v : Values F) (i : ℕ)
    {η : ℝ} (hη : 0 < η)

theorem determinant_generation (hind : Independence F i hη) (hv : Agrees F v i η)
    (lower : ∀ j, j < i → Nonempty (Reference F v j))
    (R : Reference F v i) (hborel : Borel F v i R) :
    ∃ (w : Place F (i+2) → FormalZ F) (h : ∀ j, sumBoundary F v i (w j) = 0),
      (∀ j x, x ∈ (w j).support → region F η x.val) ∧
      (∃ B : Basis (Place F (i+2)) ℚ R.K, ∀ j, B j = R.lift (liftCycle F v i (w j) (h j))) ∧
      (∀ y : (δ F v i).ker, ∃ n : ℤ, 0 < n ∧ ∃! c : Place F (i+2) → ℤ,
        n • y = ∑ j, c j • liftCycle F v i (w j) (h j)) ∧
      (basis F i).det (fun j => sumPeriods F v i (w j)) ≠ 0 ∧
      ∃ q : ℚ, q ≠ 0 ∧ NumberField.dedekindZeta F (↑(i+2:ℕ)) =
        (((q:ℝ) * scale F (i+2) * (basis F i).det
          (fun j => sumPeriods F v i (w j)) : ℝ) : ℂ) := by
  obtain ⟨w,h,hs,⟨b,hb⟩,hd,hz⟩ := determinant F v i hη hind hv lower R hborel
  refine ⟨w,h,hs,⟨b,hb⟩,?_,hd,hz⟩
  let x := fun j => liftCycle F v i (w j) (h j)
  intro y
  obtain ⟨n,c,hn,he⟩ := R.generate x b hb y
  refine ⟨n,hn,c,he,?_⟩
  intro d hd
  exact R.combination_injective x b hb (hd.symm.trans he)

/-- A nonzero period determinant already gives a rational basis, without
any valuation of the zeta function. -/
theorem basis_of_periods (R : Reference F v i)
    (w : Place F (i+2) → FormalZ F) (h : ∀ j, sumBoundary F v i (w j) = 0)
    (hd : (basis F i).det (fun j => sumPeriods F v i (w j)) ≠ 0) :
    ∃ b : Basis (Place F (i+2)) ℚ R.K, ∀ j, b j = R.lift (liftCycle F v i (w j) (h j)) := by
  let x := fun j => R.lift (liftCycle F v i (w j) (h j))
  have hc (j) : R.r ((1:ℝ) ⊗ₜ[ℚ] x j) =
      ((i+1).factorial : ℝ) • sumPeriods F v i (w j) := by
    rw [sumPeriods_eq]
    exact R.compatibility (liftCycle F v i (w j) (h j))
  have hd' : R.k.det x ≠ 0 := by
    intro hz
    have hr := IntegralCycles.regulator_change R.k (basis F i) R.r.toLinearMap x
    simp only [LinearEquiv.coe_coe,hc,hz,Rat.cast_zero,zero_mul] at hr
    rw [IntegralCycles.det_scaled (basis F i) (fun j => sumPeriods F v i (w j))
      (fun _ => ((i+1).factorial:ℝ))] at hr
    exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr (fun _ _ => by positivity)) hd hr
  obtain ⟨hi,hs⟩ := (R.k.is_basis_iff_det (v := x)).mpr (isUnit_iff_ne_zero.mpr hd')
  exact ⟨Basis.mk hi hs.ge,fun j => Basis.mk_apply hi hs.ge j⟩

/-- One finite set of arguments in the prescribed region suffices to
represent a positive multiple of each primitive element. No uniform
denominator is claimed. -/
theorem localized_generation (hind : Independence F i hη) (hv : Agrees F v i η)
    (hr : ∀ j, j < i → RationalPeriods F v j) (R : Reference F v i) :
    ∃ S : Finset (Args F), (∀ a ∈ S, region F η a.val) ∧
      ∀ y : (δ F v i).ker, ∃ (n : ℤ) (z : FormalZ F), 0 < n ∧ z.support ⊆ S ∧
        sumBoundary F v i z = 0 ∧ realize F v i z = n • y.val := by
  obtain ⟨w,h,hs,hd⟩ := integral_rank F v i hη hind hv hr
  obtain ⟨b,hb⟩ := basis_of_periods F v i R w h hd
  let x := fun j => liftCycle F v i (w j) (h j)
  refine ⟨Finset.univ.biUnion (fun j => (w j).support),?_,?_⟩
  · intro a ha
    obtain ⟨j,_,hj⟩ := Finset.mem_biUnion.mp ha
    exact hs j a hj
  intro y
  obtain ⟨n,c,hn,he⟩ := R.generate x b hb y
  refine ⟨n,∑ j, c j • w j,hn,?_,?_,?_⟩
  · intro a ha
    obtain ⟨j,hj,hja⟩ := Finsupp.mem_support_finset_sum a ha
    exact Finset.mem_biUnion.mpr ⟨j,hj,Finsupp.support_smul hja⟩
  · simp only [map_sum,map_zsmul,h,smul_zero,Finset.sum_const_zero]
  · have he' := congrArg (δ F v i).ker.subtype he
    simp only [map_sum,map_zsmul] at he' ⊢
    exact he'.symm

end ZagierIntegral
#print axioms ZagierIntegral.basis_of_periods
#print axioms ZagierIntegral.localized_generation
#print axioms ZagierIntegral.Reference.lift_injective
#print axioms ZagierIntegral.Reference.generate
#print axioms ZagierIntegral.Reference.combination_injective
#print axioms ZagierIntegral.determinant_generation
