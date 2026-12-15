import SourceZagier

/-!
# Two separate denominator conditions for the cycle comparison

A denominator may depend on an integral cycle for the determinant.
One denominator in a fixed weight is equivalent to finite generation
in the diagram, assuming the Borel data. Neither bound is asserted
for an unconstructed arithmetic regulator.
-/
noncomputable section
open scoped Classical TensorProduct
open Module NumberField PeriodCriterion ZagierIntegral ZagierReference
namespace BBDR.Published
set_option maxHeartbeats 5600000
set_option synthInstance.maxHeartbeats 460000
set_option synthInstance.maxSize 950
set_option maxRecDepth 4400

variable (F : Type) [Field F] [NumberField F] (i : ℕ)
    {A : Type} [AddCommGroup A] (ρ : A →+ target F i)

abbrev chartReg := selected F i (rationalRegulator F i ρ)

/-- A separate denominator for each individual integral cycle. -/
def PointwisePeriods : Prop :=
  ∀ z : Cycle F i, ∃ m : ℤ, m ≠ 0 ∧
    m • cyclePeriod F i z ∈ integralImage F i ρ

/-- A single denominator in this weight, uniform in all the cycles. -/
def UniformPeriods : Prop :=
  ∃ m : ℤ, m ≠ 0 ∧ ∀ z : Cycle F i,
    m • cyclePeriod F i z ∈ integralImage F i ρ

theorem clear_chart (x : ℚ ⊗[ℤ] A) :
    ∃ m : ℤ, m ≠ 0 ∧ m • chartReg F i ρ x ∈ integralImage F i ρ := by
  obtain ⟨m,a,hm,he⟩ := ZagierLocalization.clear x
  refine ⟨m,hm,a,?_⟩
  rw [← map_zsmul,he]
  exact (maps_integral F i ρ a).symm

theorem pointwise_iff :
    PointwisePeriods F i ρ ↔ ContainsPeriods F i (chartReg F i ρ) := by
  constructor
  · intro h z
    obtain ⟨m,hm,he⟩ := h z
    obtain ⟨x,hx⟩ := integralImage_subset F i ρ ⟨_,he⟩
    refine ⟨(m:ℚ)⁻¹ • x,?_⟩
    change chartReg F i ρ x = m • cyclePeriod F i z at hx
    rw [map_smul,hx,← Int.cast_smul_eq_zsmul ℚ,inv_smul_smul₀ (by exact_mod_cast hm : (m:ℚ) ≠ 0)]
    rfl
  · intro h z
    obtain ⟨x,hx⟩ := h z
    change chartReg F i ρ x = cyclePeriod F i z at hx
    rw [← hx]
    exact clear_chart F i ρ x

variable (hb : IntegralBorel F i ρ)

include hb in
theorem pointwise_diagram (h : PointwisePeriods F i ρ) :
    ∃! g : NativeQuot F standard i →+ (ℚ ⊗[ℤ] A),
      Diagram F standard i (rationalRegulator F i ρ) g := by
  obtain ⟨u,hu,_⟩ := exists_regulator_formula F i _
    (borelLaw F i _ (integral_borel F i ρ hb)) ((pointwise_iff F i ρ).mp h)
  let e := quotientEquiv F standard i
  let g := u.comp e.symm.toAddMonoidHom
  have hg : Diagram F standard i (rationalRegulator F i ρ) g := by
    apply (diagram_iff F standard i _ g).mpr
    have he : transport F standard i g = u := by
      apply AddMonoidHom.ext
      intro x
      exact congrArg u (e.symm_apply_apply x)
    rw [he]
    exact hu
  exact ⟨g,hg,fun f hf => diagram_unique F i ρ hb hf hg⟩

private theorem clear_finite (S : Finset (ℚ ⊗[ℤ] A)) :
    ∃ m : ℤ, m ≠ 0 ∧ ∀ x ∈ S, m • chartReg F i ρ x ∈ integralImage F i ρ := by
  induction S using Finset.induction_on with
  | empty => exact ⟨1,one_ne_zero,by simp⟩
  | @insert a s _ ih =>
    obtain ⟨m,hm,hs⟩ := ih
    obtain ⟨n,hn,ha⟩ := clear_chart F i ρ a
    refine ⟨m*n,mul_ne_zero hm hn,?_⟩
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · rw [mul_smul]
      exact (integralImage F i ρ).smul_mem m ha
    · rw [mul_comm,mul_smul]
      exact (integralImage F i ρ).smul_mem n (hs _ hx)

theorem uniform_of_comparison
    (hc : ComparisonExists F standard i (rationalRegulator F i ρ)) :
    UniformPeriods F i ρ := by
  obtain ⟨g,⟨S,hS⟩,hd⟩ := hc
  obtain ⟨m,hm,h⟩ := clear_finite F i ρ S
  let L := integralImage F i ρ
  let R := m • (chartReg F i ρ).toAddMonoidHom
  have hle : g.range ≤ L.toAddSubgroup.comap R := by
    rw [← hS]
    exact (AddSubgroup.closure_le _).mpr (fun _ hx => h _ hx)
  refine ⟨m * ((i+1).factorial : ℤ),mul_ne_zero hm (by exact_mod_cast (Nat.factorial_pos (i+1)).ne'),?_⟩
  intro z
  have he := (diagram_iff F standard i _ g).mp hd z
  have hz : transport F standard i g (mk F i z) ∈ g.range := ⟨_,rfl⟩
  have hh := hle hz
  change m • selected F i (rationalRegulator F i ρ) (transport F standard i g (mk F i z)) ∈ L at hh
  rw [he,Nat.cast_smul_eq_nsmul] at hh
  rw [mul_smul,natCast_zsmul]
  exact hh

include hb in
theorem comparison_iff_uniform :
    ComparisonExists F standard i (rationalRegulator F i ρ) ↔ UniformPeriods F i ρ := by
  refine ⟨uniform_of_comparison F i ρ,?_⟩
  rintro ⟨m,hm,h⟩
  obtain ⟨g,hd,_⟩ := pointwise_diagram F i ρ hb (fun z => ⟨m,hm,h z⟩)
  refine ⟨g,?_,hd⟩
  let L := integralImage F i ρ
  have hmL (x : g.range) : m • chartReg F i ρ x.val ∈ L := by
    obtain ⟨q,hq⟩ := x.property
    obtain ⟨u,rfl⟩ := (quotientEquiv F standard i).surjective q
    obtain ⟨z,rfl⟩ := mk_surjective F i u
    rw [← hq]
    change m • selected F i (rationalRegulator F i ρ) (transport F standard i g (mk F i z)) ∈ L
    rw [(diagram_iff F standard i _ g).mp hd z,Nat.cast_smul_eq_nsmul,smul_comm]
    exact L.toAddSubgroup.nsmul_mem (h z) _
  let T : ↥g.range →+ ↥L :=
    { toFun := fun x => ⟨_,hmL x⟩
      map_zero' := Subtype.ext (by change m • chartReg F i ρ 0 = 0; rw [map_zero,smul_zero])
      map_add' := fun x y => Subtype.ext (by
        change m • chartReg F i ρ (x.val + y.val) = _
        rw [map_add,smul_add]; rfl) }
  have hi := borel_injective F i _ (borelLaw F i _ (integral_borel F i ρ hb))
  obtain ⟨_,hdisc,hL,_⟩ := hb
  letI : DiscreteTopology L := hdisc
  letI : IsZLattice ℝ L := hL
  letI : Module.Finite ℤ ↥L := ZLattice.module_finite ℝ L
  apply (AddGroup.fg_iff_addSubgroup_fg _).mp
  apply Module.Finite.iff_addGroup_fg.mp
  apply Module.Finite.of_injective T.toIntLinearMap
  intro x y hxy
  have e : m • chartReg F i ρ x.val = m • chartReg F i ρ y.val := congrArg Subtype.val hxy
  rw [← Int.cast_smul_eq_zsmul ℚ,← Int.cast_smul_eq_zsmul ℚ] at e
  exact Subtype.ext (hi (smul_right_injective _ (by exact_mod_cast hm : (m:ℚ) ≠ 0) e))

/-- The localized determinant in every weight follows under pointwise
denominators, with no finite generation condition on the cycle image. -/
theorem determinant_of_pointwise
    (K : ℕ → Type) [∀ n, AddCommGroup (K n)]
    (r : ∀ j, K (j+2) →+ target F j)
    (hB : ∀ j, IntegralBorel F j (r j))
    (hP : ∀ j, PointwisePeriods F j (r j)) :
    ∀ j, ∃! g : NativeQuot F standard j →+ (ℚ ⊗[ℤ] K (j+2)),
      Diagram F standard j (rationalRegulator F j (r j)) g ∧
      Function.Injective g ∧ ∀ η : ℝ, 0 < η → Result F standard j g η := by
  choose g hd using fun j => (pointwise_diagram F j (r j) (hB j) (hP j)).exists
  have hres := integral_zagier_all_weights F standard K r g hB hd
  intro j
  exact ⟨g j,⟨hd j,diagram_injective F standard j _ _ (hd j),hres j⟩,
    fun _ h => diagram_unique F j (r j) (hB j) h.1 (hd j)⟩

end BBDR.Published
#print axioms BBDR.Published.pointwise_iff
#print axioms BBDR.Published.pointwise_diagram
#print axioms BBDR.Published.uniform_of_comparison
#print axioms BBDR.Published.comparison_iff_uniform
#print axioms BBDR.Published.determinant_of_pointwise
