import TorusMain
import PhaseCurve

/-!
# Coordinate displacement of a Fourier polynomial

The mixed embedding is paired with the continuous dual basis. This
normalization gives the actual torus translation by β/H^r, with no
unidentified factor in the exponential.
-/
noncomputable section
open NumberField Finset Real Filter Module.Free MeasureTheory
open NumberField.mixedEmbedding (mixedSpace)
open WeightFive.FourierCount
open scoped Classical
namespace RealShift
open TorusSum MainData ContinuousCenter TileScales GlobalSieve
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 200000
variable {F : Type} [Field F] [NumberField F]

def dual (F : Type) [Field F] [NumberField F] :
    (Axis F → ℝ) →L[ℝ] (mixedSpace F →L[ℝ] ℝ) :=
  ∑ j : Axis F, (ContinuousLinearMap.proj j : (Axis F → ℝ) →L[ℝ] ℝ).smulRight
    ((ContinuousLinearMap.proj j : (Axis F → ℝ) →L[ℝ] ℝ).comp
      (TileApprox.chart F).symm.toContinuousLinearMap)

def shift (Y : ℝ) (β : Axis F → ℝ) : UnitAddTorus (Axis F) :=
  fun j => ((β j / Y : ℝ) : UnitAddCircle)

def embed (x : 𝓞 F) := mixedEmbedding F (algebraMap (𝓞 F) F x)

theorem eval (β : Axis F → ℝ) (x : 𝓞 F) :
    dual F β (embed x) = ∑ j, β j * (coords F x j : ℝ) := by
  have he : (TileApprox.chart F).symm (embed x) =
      AmbientTile.scaled (RingOfIntegers.basis F) 1 x := by
    apply (TileApprox.chart F).symm_apply_eq.mpr
    simp [embed, TileApprox.chart_scaled]
  simp only [dual,ContinuousLinearMap.sum_apply,ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe,he,ContinuousLinearMap.proj_apply,smul_eq_mul]
  exact sum_congr rfl fun j _ => by rw [AmbientTile.scaled,div_one]; rfl

theorem phase_real (Y : ℝ) (β : Axis F → ℝ) (x : 𝓞 F) :
    phase (coords F) x (shift Y β) =
      DisplacedPhase.phase (Y⁻¹ • dual F β) (embed x) := by
  simp only [phase, UnitAddTorus.mFourier, ContinuousMap.coe_mk, fourier_apply,
    shift, ← AddCircle.coe_zsmul, AddCircle.toCircle_apply_mk, Circle.coe_exp,
    DisplacedPhase.phase, ContinuousLinearMap.smul_apply, smul_eq_mul, eval,
    mul_sum,Complex.ofReal_sum,sum_mul,Complex.exp_sum]
  refine prod_congr rfl fun j _ => ?_
  rw [zsmul_eq_mul,div_one,div_eq_mul_inv]
  congr 3
  ring

def coeff (H : ℝ) (s : ℕ) (a : 𝓞 F) := (H^s)⁻¹ • embed a
variable {C : Type*} [Fintype C] {P : Family (Axis F) C}
  {k l m : ℕ} {L L' : ℝ} {T : Finset C}

theorem draw_shift (S : C → Finset (𝓞 F)) (H : ℝ) (s : ℕ) (a : 𝓞 F)
    (β : Axis F → ℝ) (x : Test F P k T L) (v : Test F P k T L')
    (hi : v.i = x.i) (hj : v.j = x.j)
    (hv : ∀ y, v.Z y = x.Z y * DisplacedPhase.phase (dual F β)
      (coeff H s a * ∏ j, TileApprox.chart F (y j))) :
    draw S H v = TorusSum.shift (draw S H x) a (shift (H^(s+k+1)) β) := by
  cases x
  cases v
  dsimp only at hi hj hv
  cases hi
  cases hj
  unfold draw TorusSum.shift BlockIntegral.block
  congr 1
  try apply heq_of_eq
  funext p
  dsimp only
  split
  · rw [hv, phase_real, Fintype.prod_option]
    have h := DisplacedPhase.translated_factor H 0 (dual F β) s univ a p.1.val
      (fun i => (p.2 i).val)
    have hz (z : mixedSpace F) : DisplacedPhase.phase 0 z = 1 := by
      simp [DisplacedPhase.phase]
    simp only [card_univ,Fintype.card_fin,zero_add,hz,one_mul] at h
    simp only [frequency,embed,coeff,Option.elim_none,Option.elim_some]
    rw [h]
    simp only [DisplacedPhase.point]
    rw [mul_left_comm]
  · simp [*]

end RealShift
#print axioms RealShift.eval
#print axioms RealShift.phase_real
#print axioms RealShift.draw_shift
