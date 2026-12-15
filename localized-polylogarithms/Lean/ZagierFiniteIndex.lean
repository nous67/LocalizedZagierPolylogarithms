import ZagierClassical

/-!
# Finite index for lifted cycles

For a rational basis supplied by lifts, the quotient of the primitive group
by the integral combinations of those lifts is torsion. If the primitive
group is finitely generated, that quotient is finite and its order works
as a single positive multiplier for all primitive elements.
-/
noncomputable section
open NumberField Module PeriodCriterion
open scoped Classical TensorProduct
namespace ZagierIntegral
open ZagierComparison
set_option maxHeartbeats 6800000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 4100

theorem finiteIndex_of_multiples {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (L : A →+ B) [AddGroup.FG B]
    (h : ∀ y : B, ∃ (n : ℤ) (c : A), 0 < n ∧ n • y = L c) :
    L.range.FiniteIndex := by
  apply AddSubgroup.finiteIndex_iff_finite_quotient.mpr
  apply AddCommGroup.finite_of_fg_torsion
  intro z
  obtain ⟨y,rfl⟩ := QuotientAddGroup.mk_surjective z
  obtain ⟨n,c,hn,he⟩ := h y
  refine isOfFinAddOrder_iff_zsmul_eq_zero.mpr ⟨n,hn.ne',?_⟩
  change n • (QuotientAddGroup.mk' L.range) y = 0
  rw [← map_zsmul]
  exact (QuotientAddGroup.eq_zero_iff _).mpr ⟨c,he.symm⟩

section Generation
variable {F : Type} [Field F] {v : Values F} {i : ℕ} (R : Reference F v i)
    {I : Type} [Fintype I] (x : I → (δ F v i).ker)
    (b : Basis I ℚ R.K) (hb : ∀ j, b j = R.lift (x j))

include hb in
theorem Reference.finiteIndex (hfg : (δ F v i).ker.FG) :
    (ZagierBasis.combine x).range.FiniteIndex := by
  haveI := (AddGroup.fg_iff_addSubgroup_fg _).mpr hfg
  exact finiteIndex_of_multiples (ZagierBasis.combine x) (R.generate x b hb)

include hb in
theorem Reference.generate_index (hfg : (δ F v i).ker.FG) :
    0 < (ZagierBasis.combine x).range.index ∧
      ∀ y : (δ F v i).ker, ∃! c : I → ℤ,
        ((ZagierBasis.combine x).range.index : ℤ) • y = ∑ j, c j • x j := by
  refine ⟨Nat.pos_of_ne_zero (AddSubgroup.finiteIndex_iff.mp (R.finiteIndex x b hb hfg)),?_⟩
  intro y
  rw [natCast_zsmul]
  obtain ⟨c,hc⟩ := (ZagierBasis.combine x).range.nsmul_index_mem y
  refine ⟨c,hc.symm,?_⟩
  intro d hd
  exact R.combination_injective x b hb (hd.symm.trans hc.symm)

include hb in
theorem Reference.generate_uniform (hfg : (δ F v i).ker.FG) :
    ∃ n : ℤ, 0 < n ∧ ∀ y : (δ F v i).ker, ∃! c : I → ℤ,
      n • y = ∑ j, c j • x j := by
  obtain ⟨hn,h⟩ := R.generate_index x b hb hfg
  exact ⟨_,Int.natCast_pos.mpr hn,h⟩

include hb in
/-- The finite generation hypothesis is also necessary. Uniform coordinates
give an embedding into the finitely generated free abelian coefficient group. -/
theorem Reference.fg_iff_generate_uniform :
    (δ F v i).ker.FG ↔
      ∃ n : ℤ, 0 < n ∧ ∀ y : (δ F v i).ker, ∃! c : I → ℤ,
        n • y = ∑ j, c j • x j := by
  refine ⟨R.generate_uniform x b hb,?_⟩
  rintro ⟨n,hn,h⟩
  choose c hc using fun y => (h y).exists
  change ∀ y, n • y = ZagierBasis.combine x (c y) at hc
  let C : (δ F v i).ker →+ (I → ℤ) :=
    { toFun := c
      map_zero' := by
        apply R.combination_injective x b hb
        rw [← hc,smul_zero,map_zero]
      map_add' := fun u v => by
        apply R.combination_injective x b hb
        rw [map_add,← hc,← hc,← hc,smul_add] }
  apply (AddGroup.fg_iff_addSubgroup_fg _).mp
  apply Module.Finite.iff_addGroup_fg.mp
  apply Module.Finite.of_injective C.toIntLinearMap
  intro y z he
  change c y = c z at he
  have eq : n • y = n • z := by rw [hc,hc,he]
  have eq' := congrArg R.lift eq
  rw [map_zsmul,map_zsmul,← Int.cast_smul_eq_zsmul ℚ,← Int.cast_smul_eq_zsmul ℚ] at eq'
  exact R.lift_injective (smul_right_injective R.K (show (n:ℚ) ≠ 0 by exact_mod_cast hn.ne') eq')

end Generation

variable (F : Type) [Field F] [NumberField F] (v : Values F) (i : ℕ) {η : ℝ} (hη : 0 < η)

/-- A single family with nonzero classical determinant, finite index, and
a uniform denominator. This uses no special-value formula. -/
theorem finite_index_generation (hind : Independence F i hη) (hv : Agrees F v i η)
    (hr : ∀ j, j < i → RationalPeriods F v j)
    (R : Comparison F v i) (hfg : (δ F v i).ker.FG) :
    ∃ (w : Place F (i+2) → FormalZ F) (h : ∀ j, sumBoundary F v i (w j) = 0),
      (∀ j x, x ∈ (w j).support → region F η x.val) ∧
      (∃ B : Basis (Place F (i+2)) ℚ R.K, ∀ j, B j = R.ψ ⟨w j,h j⟩) ∧
      (ZagierBasis.combine (fun j => liftCycle F v i (w j) (h j))).range.FiniteIndex ∧
      (∃ n : ℤ, 0 < n ∧ ∀ y : (δ F v i).ker, ∃! c : Place F (i+2) → ℤ,
        n • y = ∑ j, c j • liftCycle F v i (w j) (h j)) ∧
      (basis F i).det (fun j => classicalColumn F i (w j)) ≠ 0 := by
  obtain ⟨w,h,hs,hd⟩ := integral_rank F v i hη hind hv hr
  let R' := R.ref F v i
  obtain ⟨b,hb⟩ := basis_of_periods F v i R' w h hd
  let x := fun j => liftCycle F v i (w j) (h j)
  have heq : (fun j => sumPeriods F v i (w j)) = (fun j => classicalColumn F i (w j)) :=
    funext fun j => classical_eq F v i hv _ (hs j)
  rw [heq] at hd
  exact ⟨w,h,hs,⟨b,fun j => (hb j).trans (R.ref_lift F v i _ (h j))⟩,
    R'.finiteIndex x b hb hfg,R'.generate_uniform x b hb hfg,hd⟩

/-- A single positive integer and a single finite set of allowed arguments
suffice to represent every primitive element after scaling. -/
theorem localized_generation_uniform (hind : Independence F i hη) (hv : Agrees F v i η)
    (hr : ∀ j, j < i → RationalPeriods F v j) (R : Reference F v i)
    (hfg : (δ F v i).ker.FG) :
    ∃ (S : Finset (Args F)) (n : ℤ), (∀ a ∈ S, region F η a.val) ∧ 0 < n ∧
      ∀ y : (δ F v i).ker, ∃ z : FormalZ F, z.support ⊆ S ∧
        sumBoundary F v i z = 0 ∧ realize F v i z = n • y.val := by
  obtain ⟨w,h,hs,hd⟩ := integral_rank F v i hη hind hv hr
  obtain ⟨b,hb⟩ := basis_of_periods F v i R w h hd
  let x := fun j => liftCycle F v i (w j) (h j)
  obtain ⟨n,hn,hc⟩ := R.generate_uniform x b hb hfg
  refine ⟨Finset.univ.biUnion (fun j => (w j).support),n,?_,hn,?_⟩
  · intro a ha
    obtain ⟨j,_,hj⟩ := Finset.mem_biUnion.mp ha
    exact hs j a hj
  intro y
  obtain ⟨c,he⟩ := (hc y).exists
  refine ⟨∑ j, c j • w j,?_,?_,?_⟩
  · intro a ha
    obtain ⟨j,hj,hja⟩ := Finsupp.mem_support_finset_sum a ha
    exact Finset.mem_biUnion.mpr ⟨j,hj,Finsupp.support_smul hja⟩
  · simp only [map_sum,map_zsmul,h,smul_zero,Finset.sum_const_zero]
  · have he' := congrArg (δ F v i).ker.subtype he
    simp only [map_sum,map_zsmul] at he' ⊢
    exact he'.symm

end ZagierIntegral
#print axioms ZagierIntegral.finiteIndex_of_multiples
#print axioms ZagierIntegral.Reference.finiteIndex
#print axioms ZagierIntegral.Reference.generate_index
#print axioms ZagierIntegral.Reference.generate_uniform
#print axioms ZagierIntegral.finite_index_generation
#print axioms ZagierIntegral.Reference.fg_iff_generate_uniform
#print axioms ZagierIntegral.localized_generation_uniform
