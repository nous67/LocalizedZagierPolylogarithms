import GoncharovPeriodDepth
import GoncharovSeparation

/-!
# Depth from separation of the realified primitive kernels

Only injectivity on the kernel of each rational differential is needed
after scalar extension. Flatness identifies those kernels and retains
separation in the presence of any number of untouched tensor factors.
-/

noncomputable section
open scoped Classical TensorProduct
open GoncharovCut GoncharovCut.Presentation Goncharov DirectSymbol
open TensorProduct.AlgebraTensorModule (distribBaseChange)
namespace GoncharovPeriod
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 320000
set_option synthInstance.maxSize 740
set_option maxRecDepth 3400

section Separation

variable {M D I : Type} [AddCommGroup M] [Module ℚ M] [AddCommGroup D] [Module ℚ D]
    (d : M →ₗ[ℚ] D) (p : M →ₗ[ℚ] (I → ℝ))

/-- Separation requires neither a chosen basis nor a dimension formula. -/
def Sep : Prop :=
  Function.Injective ((p.comp (LinearMap.ker d).subtype).liftBaseChange ℝ)

theorem lift_kernel :
    (p.comp (LinearMap.ker d).subtype).liftBaseChange ℝ =
      (p.liftBaseChange ℝ).comp ((LinearMap.ker d).subtype.baseChange ℝ) := by
  apply ext_rational
  intro x
  rw [LinearMap.liftBaseChange_tmul, LinearMap.comp_apply, LinearMap.comp_apply,
    LinearMap.baseChange_tmul, LinearMap.liftBaseChange_tmul]

theorem Sep.primitive_joint (h : Sep d p) (x : ℝ ⊗[ℚ] M)
    (hd : d.baseChange ℝ x = 0) (hp : p.liftBaseChange ℝ x = 0) : x = 0 := by
  have hx : x ∈ LinearMap.range ((LinearMap.ker d).subtype.baseChange ℝ) := by
    rw [show LinearMap.range ((LinearMap.ker d).subtype.baseChange ℝ) =
        LinearMap.ker (d.baseChange ℝ) from (Module.Flat.ker_lTensor_eq ℝ ℝ d).symm]
    exact LinearMap.mem_ker.mpr hd
  obtain ⟨y,rfl⟩ := hx
  rw [Sep, lift_kernel] at h
  have hy := (injective_iff_map_eq_zero _).mp h y hp
  rw [hy, map_zero]

variable [Fintype I]

theorem Det.sep (h : Det d p) : Sep d p := by
  rw [Sep, lift_kernel]
  exact primitive_injective d _ (h.regular d p)

theorem Sep.joint {E W : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup W] [Module ℝ W]
    (h : Sep d p) (e : (ℝ ⊗[ℚ] D) →ₗ[ℝ] E) (he : Function.Injective e)
    (z : (ℝ ⊗[ℚ] M) ⊗[ℝ] W)
    (hd : (e.comp (d.baseChange ℝ)).rTensor W z = 0)
    (hp : read (p.liftBaseChange ℝ) W z = 0) : z = 0 := by
  apply GoncharovSeparation.tensor_joint _ _ (h.primitive_joint d p) z
  · apply Module.Flat.rTensor_preserves_injective_linearMap (M := W) e he
    rw [map_zero, ← LinearMap.comp_apply, ← LinearMap.rTensor_comp]
    exact hd
  · apply (TensorProduct.comm ℝ (I → ℝ) W).injective
    apply (TensorProduct.piScalarRight ℝ ℝ W I).injective
    rw [map_zero, map_zero]
    exact hp

end Separation

namespace RationalData
variable {F V : Type} [Field F] [AddCommGroup V] [Module ℚ V]
    {B : Coalgebra F V} (R : RationalData B) (i : ℕ)

/-- The separation assumptions range only over the weights used by the cut. -/
structure Separates : Prop where
  bottom : Sep R.base (R.period 0)
  next : ∀ m, m < i → Sep (R.step m) (R.period (m+1))

variable [NumberField F]

theorem Determinants.separates (h : R.Determinants i) : R.Separates i :=
  ⟨h.bottom.sep _ _, fun m hm => (h.next m hm).sep _ _⟩

theorem T_vanish_of_separation (hp : R.Separates i)
    (y : ℝ ⊗[ℚ] B.Letters i) (hy : R.real.A i y = 0) (m r : ℕ) (h : m+r ≤ i) :
    R.real.T i m r y = 0 := by
  induction m generalizing r with
  | zero =>
    let e := (IntegralCycles.realExteriorEquiv (Full.G F) 2).symm
    refine hp.bottom.joint _ _ e.toLinearMap e.injective _ ?_
      (R.real.read_zero i y hy 0 r h)
    have ht := R.real.A_bottom i y ⟨r+2, by omega⟩
    rw [if_pos (by dsimp; omega), hy] at ht
    exact ht.symm
  | succ m ih =>
    let e := distribBaseChange ℚ ℝ ↥(B.K (m+2)) (Full.G F)
    refine (hp.next m (by omega)).joint (R.step m) (R.period (m+1))
      (E := U B m ⊗[ℝ] RealLog F) (W := TensorPower ℝ r (RealLog F))
      e.toLinearMap e.injective (R.real.T i (m+1) r y) ?_
      (R.real.read_zero i y hy (m+1) r h)
    have ht := ih (r+1) (by omega)
    rw [Data.T_succ] at ht
    apply (join (U B m) (RealLog F) r).injective
    rw [map_zero]
    exact ht

private theorem cancel_empty {M D : Type*} [AddCommGroup M] [Module ℝ M]
    [AddCommGroup D] [Module ℝ D] (z : M)
    (h : z ⊗ₜ[ℝ] DirectSymbol.pure 0 (0 : D) = 0) : z = 0 := by
  let s := PiTensorProduct.isEmptyEquiv (R := ℝ) (s := fun _ : Fin 0 => D) (Fin 0)
  have he := congrArg (s.toLinearMap.lTensor M) h
  rw [LinearMap.lTensor_tmul, map_zero] at he
  have he' := congrArg (TensorProduct.rid ℝ M) he
  simpa [s, DirectSymbol.pure] using he'

theorem injective_of_separation (hp : R.Separates i) : Function.Injective (R.real.A i) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro y hy
  apply (Data.unpack B i).injective
  rw [map_zero]
  funext m
  have ht := R.T_vanish_of_separation i hp y hy m.val 0 (by omega)
  rw [Data.T, Data.component, dif_pos m.isLt] at ht
  exact cancel_empty (D := RealLog F) (Data.unpack B i y m) ht

variable {η : ℝ} (hη : 0 < η) (hp : R.Separates i)
    (hs : R.TailWedge) (hw : R.BottomWedge) (hf : R.Formulas i η)
include hη hp hs hw hf

theorem simultaneous_of_separation :
    LinearMap.range (R.real.A i) = GoncharovTensor.space F i ∧
    Submodule.span ℚ (Set.range (B.symbols i (η:=η))) = ⊤ :=
  B.generation i hη (R.real.A i) (R.injective_of_separation i hp)
    (fun y => (GoncharovTensor.local_iff F i _).mp
      (R.local_tests hs hw i ((1:ℝ) ⊗ₜ[ℚ] y)))
    (R.real.hcol i η (R.evaluates i η hf))

theorem depth_of_separation (hi : iSupIndep B.weights) (ha : B.Anti) (hj : B.Jacobi) :
    Submodule.span ℚ (Set.range (B.symbols i (η:=η))) = ⊤ ∧
    B.depthResult i (asUnit (F:=F) (η:=η)) hi ha hj := by
  have hg := (R.simultaneous_of_separation i hη hp hs hw hf).2
  exact ⟨hg,B.depthResult_of_generation i _ hg hi ha hj⟩

end RationalData
end GoncharovPeriod

#print axioms GoncharovPeriod.Sep.primitive_joint
#print axioms GoncharovPeriod.Sep.joint
#print axioms GoncharovPeriod.RationalData.Determinants.separates
#print axioms GoncharovPeriod.RationalData.injective_of_separation
#print axioms GoncharovPeriod.RationalData.simultaneous_of_separation
#print axioms GoncharovPeriod.RationalData.depth_of_separation
