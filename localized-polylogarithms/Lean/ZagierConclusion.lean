import ZagierRegulator
import ZagierFiniteIndex

/-!
# Rank, a localized determinant and the index of the chosen classes

The two inputs to the rank implication are the real independence of an
ambient regulator basis and the period diagram in each relevant weight.
Finite generation of the image, as in BBDR 4.7, further yields finite
index. The zeta value uses the reference basis identity in the top weight.
-/
noncomputable section
open Module NumberField PeriodCriterion ZagierIntegral ZagierReference
open scoped Classical TensorProduct
namespace Zagier
set_option maxHeartbeats 6900000
set_option synthInstance.maxHeartbeats 390000
set_option synthInstance.maxSize 600
set_option maxRecDepth 4700
variable (F : Type) [Field F] [NumberField F] (i : ℕ) (R : Diagram F i)

def Diagram.reference : Reference F (globalValues F) i where
  K := R.K
  k := R.k
  r := (R.extend F i).choose
  lift := R.ψ
  compatibility x := ((R.extend F i).choose_spec _).trans (R.commutes x)

theorem Diagram.injective : Function.Injective R.ψ :=
  (R.reference F i).lift_injective

theorem Diagram.finite (hfg : R.ψ.range.FG) : (Primitives F (globalValues F) i).FG := by
  haveI := (AddGroup.fg_iff_addSubgroup_fg _).mpr hfg
  haveI : Module.Finite ℤ ↥R.ψ.range := Module.Finite.iff_addGroup_fg.mpr inferInstance
  apply (AddGroup.fg_iff_addSubgroup_fg _).mp
  apply Module.Finite.iff_addGroup_fg.mp
  apply Module.Finite.of_injective R.ψ.rangeRestrict.toIntLinearMap
  intro x y h
  exact R.injective F i (congrArg Subtype.val h)

variable (earlier : ∀ j, j < i → Nonempty (Diagram F j)) {η : ℝ} (hη : 0 < η)
include earlier hη

theorem uniform_support (hfg : R.ψ.range.FG) :
    ∃ (S : Finset (Args F)) (n : ℤ), (∀ a ∈ S, region F η a.val) ∧ 0 < n ∧
      ∀ y : Primitives F (globalValues F) i, ∃ z : FormalZ F, z.support ⊆ S ∧
        sumBoundary F (globalValues F) i z = 0 ∧
        realize F (globalValues F) i z = n • y.val :=
  localized_generation_uniform F (globalValues F) i hη
    (ZagierComparison.independence F i hη) (global_agrees F i η)
    (lower_rational F i (lower_comparisons F i earlier)) (R.reference F i) (R.finite F i hfg)

/-- Both conclusions of the classical rank and determinant statement, with
a common multiplier valid for every primitive element of the same weight. -/
theorem rank_and_determinant (hfg : R.ψ.range.FG) (hz : R.borel F i) :
    Submodule.span ℚ (Set.range R.ψ) = ⊤ ∧
    ∃ (w : Place F (i+2) → FormalZ F)
      (h : ∀ j, sumBoundary F (globalValues F) i (w j) = 0),
      (∀ j x, x ∈ (w j).support → region F η x.val) ∧
      (∃ B : Basis (Place F (i+2)) ℚ R.K, ∀ j,
        B j = R.ψ (liftCycle F (globalValues F) i (w j) (h j))) ∧
      (ZagierBasis.combine (fun j => liftCycle F (globalValues F) i (w j) (h j))).range.FiniteIndex ∧
      (∃ n : ℤ, 0 < n ∧ ∀ y : Primitives F (globalValues F) i,
        ∃! c : Place F (i+2) → ℤ, n • y =
          ∑ j, c j • liftCycle F (globalValues F) i (w j) (h j)) ∧
      (basis F i).det (fun j => classicalColumn F i (w j)) ≠ 0 ∧
      ∃ q : ℚ, q ≠ 0 ∧ NumberField.dedekindZeta F (↑(i+2:ℕ)) =
        (((q:ℝ) * scale F (i+2) * (basis F i).det
          (fun j => classicalColumn F i (w j)) : ℝ) : ℂ) := by
  obtain ⟨w,h,hs,⟨b,hb⟩,_,hd,hq⟩ := classical_formula F i R earlier hη hz
  let x := fun j => liftCycle F (globalValues F) i (w j) (h j)
  have he : ∀ j, b j = (R.reference F i).lift (x j) := hb
  have hf := R.finite F i hfg
  exact ⟨primitive_span F i R earlier,w,h,hs,⟨b,he⟩,
    (R.reference F i).finiteIndex x b he hf,
    (R.reference F i).generate_uniform x b he hf,hd,hq⟩

end Zagier
#print axioms Zagier.Diagram.injective
#print axioms Zagier.Diagram.finite
#print axioms Zagier.uniform_support
#print axioms Zagier.rank_and_determinant
