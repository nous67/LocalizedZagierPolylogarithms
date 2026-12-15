import ZagierManuscript
import ZagierParityExtend
import ZagierZetaPositive

/-!
# The two literature statements in selected coordinates

Borel's formula is used for an ambient rational basis. The only
comparison needed is membership of each cycle period in the regulator
image. No map, finite generation, independence or lower bound on the
rank of the cycle image occurs in this membership condition.
-/
noncomputable section
open scoped Classical TensorProduct
open Module NumberField PeriodCriterion ZagierIntegral ZagierReference
namespace BBDR
set_option maxHeartbeats 6400000
set_option synthInstance.maxHeartbeats 490000
set_option synthInstance.maxSize 950
set_option maxRecDepth 4400

variable (F : Type) [Field F] [NumberField F] (i : ℕ)
    {E : Type} [AddCommGroup E] [Module ℚ E]
    (r : E →ₗ[ℚ] Reg F i)

/-- Rank and covolume on a single ambient basis. -/
def BorelLaw : Prop :=
  ∃ (b : Basis (Place F (i+2)) ℚ E) (q : ℚ),
    (dedekindZeta F (↑(i+2:ℕ))).re * Real.sqrt |(NumberField.discr F : ℝ)| =
    (q:ℝ) * Real.pi ^ ((i+2) * (finrank ℚ F - Fintype.card (Place F (i+2)))) *
      |(basis F i).det (fun j => r (b j))|

omit [NumberField F] in
/-- Pointwise containment on representatives. No choices are required
to be additive or even compatible with the zero-period subgroup. -/
def ContainsPeriods : Prop :=
  ∀ z : Cycle F i, sumPeriods F (globalValues F) i z.val ∈ LinearMap.range r

omit [NumberField F] in
def RegulatorFormula (g : Quot F i →+ E) : Prop :=
  ∀ z : Cycle F i, r (g (mk F i z)) =
    ((i+1).factorial:ℝ) • sumPeriods F (globalValues F) i z.val

omit [NumberField F] in
theorem contains_of_formula (g : Quot F i →+ E) (hg : RegulatorFormula F i r g) :
    ContainsPeriods F i r := by
  intro z
  have h : ((i+1).factorial:ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos (i+1)).ne'
  refine ⟨((i+1).factorial:ℚ)⁻¹ • g (mk F i z),?_⟩
  rw [map_smul,hg,← Rat.cast_smul_eq_qsmul ℝ,Rat.cast_inv,Rat.cast_natCast,
    inv_smul_smul₀ h]

variable (hr : BorelLaw F i r)

theorem borel_nondegenerate :
    hr.choose_spec.choose ≠ 0 ∧
    LinearIndependent ℝ (fun j => r (hr.choose j)) := by
  have hpos : (dedekindZeta F (↑(i+2:ℕ))).re * Real.sqrt |(NumberField.discr F : ℝ)| ≠ 0 :=
    mul_ne_zero (zeta_positive F i).ne'
      (Real.sqrt_pos_of_pos (abs_pos.mpr (Int.cast_ne_zero.mpr (NumberField.discr_ne_zero F)))).ne'
  rw [hr.choose_spec.choose_spec] at hpos
  refine ⟨fun h => hpos (by rw [h,Rat.cast_zero,zero_mul,zero_mul]),?_⟩
  have hd : (basis F i).det (fun j => r (hr.choose j)) ≠ 0 :=
    fun h => hpos (mul_eq_zero_of_right _ (abs_eq_zero.mpr h))
  exact ((basis F i).is_basis_iff_det.mpr (isUnit_iff_ne_zero.mpr hd)).1

include hr in
theorem borel_injective : Function.Injective r :=
  LinearMap.injective_of_linearIndependent hr.choose.span_eq
    ((borel_nondegenerate F i r hr).2.restrict_scalars' ℚ)

variable (hc : ContainsPeriods F i r)

include hr hc in
theorem exists_regulator_formula :
    ∃! g : Quot F i →+ E, RegulatorFormula F i r g := by
  have hs (x : Quot F i) : ∃ y, r y = ((i+1).factorial:ℝ) • period F i x := by
    obtain ⟨z,rfl⟩ := mk_surjective F i x
    obtain ⟨y,hy⟩ := hc z
    exact ⟨(i+1).factorial • y,by rw [map_nsmul,hy,period_mk,Nat.cast_smul_eq_nsmul]⟩
  choose f hf using hs
  let g : Quot F i →+ E := {
    toFun := f
    map_zero' := borel_injective F i r hr (by rw [hf,map_zero,smul_zero,map_zero])
    map_add' := fun x y => borel_injective F i r hr (by
      rw [hf,map_add,smul_add,map_add,hf,hf]) }
  refine ⟨g,fun z => hf (mk F i z),?_⟩
  intro u hu
  apply AddMonoidHom.ext
  intro x
  obtain ⟨z,rfl⟩ := mk_surjective F i x
  exact borel_injective F i r hr ((hu z).trans (hf (mk F i z)).symm)

def regulatorLift : Quot F i →+ E := (exists_regulator_formula F i r hr hc).exists.choose

theorem regulatorLift_formula : RegulatorFormula F i r (regulatorLift F i r hr hc) :=
  (exists_regulator_formula F i r hr hc).exists.choose_spec

theorem regulatorLift_unique (g : Quot F i →+ E) (hg : RegulatorFormula F i r g) :
    g = regulatorLift F i r hr hc :=
  (exists_regulator_formula F i r hr hc).unique hg (regulatorLift_formula F i r hr hc)

end BBDR
#print axioms BBDR.contains_of_formula
#print axioms BBDR.borel_nondegenerate
#print axioms BBDR.borel_injective
#print axioms BBDR.exists_regulator_formula
#print axioms BBDR.regulatorLift_unique
