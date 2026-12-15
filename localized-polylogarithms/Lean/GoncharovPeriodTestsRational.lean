import GoncharovPeriodTestsExtend
import GoncharovPeriodRational

/-!
# Rational equations suffice for all real tensor tests

The two identities involve a single input and two adjacent differential
steps. The exterior products are taken in the rational multiplicative group.
-/
noncomputable section
open scoped TensorProduct
open GoncharovCut GoncharovCut.Presentation DirectSymbol
namespace GoncharovPeriod
set_option maxHeartbeats 700000
set_option synthInstance.maxHeartbeats 420000
set_option synthInstance.maxSize 720
set_option maxRecDepth 3500

theorem ext_rational {E H : Type*} [AddCommGroup E] [Module ℚ E]
    [AddCommGroup H] [Module ℝ H]
    {f g : (ℝ ⊗[ℚ] E) →ₗ[ℝ] H} (h : ∀ e, f ((1:ℝ) ⊗ₜ[ℚ] e) = g ((1:ℝ) ⊗ₜ[ℚ] e)) :
    f = g := by
  apply LinearMap.ext
  intro z
  induction z using TensorProduct.induction_on with
  | zero => rw [map_zero, map_zero]
  | add x y hx hy => rw [map_add, map_add, hx, hy]
  | tmul r e =>
    have he : r ⊗ₜ[ℚ] e = r • ((1:ℝ) ⊗ₜ[ℚ] e) := by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    rw [he, map_smul, map_smul, h]

namespace RationalData
variable {F V : Type} [Field F] [AddCommGroup V] [Module ℚ V]
    {B : Coalgebra F V} (R : RationalData B)

def TailWedge : Prop :=
  ∀ m, (tailWedgeQ ↥(B.K (m+2)) (Full.G F)).comp
    (((R.step m).rTensor (Full.G F)).comp (R.step (m+1))) = 0

def BottomWedge : Prop :=
  (wedgeQ (Full.G F)).comp ((R.base.rTensor (Full.G F)).comp (R.step 0)) = 0

theorem step_extend (m : ℕ) (x : B.K (m+1+2)) :
    R.real.step m ((1:ℝ) ⊗ₜ[ℚ] x) = extendTwo _ _ (R.step m x) := rfl

theorem base_extend (x : B.K 2) :
    R.real.base ((1:ℝ) ⊗ₜ[ℚ] x) = extendAlt _ 2 (R.base x) := rfl

theorem real_tail (h : R.TailWedge) : R.real.TailSymmetry := by
  intro m
  refine ext_rational (E := ↥(B.K (m+1+1+2)))
    (H := (U B m ⊗[ℝ] RealLog F) ⊗[ℝ] RealLog F) ?_
  intro x
  have he := exchangeQ_of_wedge ((R.step m).rTensor _ (R.step (m+1) x))
    (LinearMap.congr_fun (h m) x)
  simp only [LinearMap.comp_apply, R.step_extend, extend_step _ _ (R.step_extend m),
    extend_exchange, he]

theorem real_bottom (h : R.BottomWedge) : R.real.BottomWedge := by
  apply ext_rational
  intro x
  have he : wedgeQ _ (R.base.rTensor _ (R.step 0 x)) = 0 := LinearMap.congr_fun h x
  rw [LinearMap.comp_apply, LinearMap.comp_apply, R.step_extend,
    extend_boundary _ _ R.base_extend, he, map_zero, LinearMap.zero_apply]

variable [NumberField F]

theorem local_tests (hs : R.TailWedge) (hw : R.BottomWedge) (i : ℕ)
    (y : ℝ ⊗[ℚ] B.Letters i) : GoncharovTensor.LocalTests F i (R.real.A i y) :=
  R.real.local_tests (R.real_tail hs) (R.real_bottom hw) i y

theorem range_le_space (hs : R.TailWedge) (hw : R.BottomWedge) (i : ℕ) :
    LinearMap.range (R.real.A i) ≤ GoncharovTensor.space F i :=
  R.real.range_le_space (R.real_tail hs) (R.real_bottom hw) i

end RationalData
end GoncharovPeriod

#print axioms GoncharovPeriod.RationalData.real_tail
#print axioms GoncharovPeriod.RationalData.real_bottom
#print axioms GoncharovPeriod.RationalData.local_tests
#print axioms GoncharovPeriod.RationalData.range_le_space
