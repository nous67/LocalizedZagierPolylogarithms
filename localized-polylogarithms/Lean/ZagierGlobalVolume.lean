import GoncharovLocalJoint

/-!
# Regulator volume from an unrestricted period determinant

The integral cycles can have arbitrary support. Passing from the
classical period columns to the comparison regulator multiplies their
determinant by the factorial to the number of places. This factor
is rational and nonzero.
-/
noncomputable section
open scoped Classical TensorProduct
open NumberField PeriodCriterion ZagierIntegral ZagierReference
namespace GoncharovCut.Presentation.Spec
set_option maxHeartbeats 5200000
set_option synthInstance.maxHeartbeats 440000
set_option synthInstance.maxSize 900
set_option maxRecDepth 4200

variable (F : Type) [Field F] [NumberField F] (i : ℕ)
    (w : Place F (i+2) → FormalZ F) (R : BBDR.Input F i)
    (hw : ∀ j, sumBoundary F (globalValues F) i (w j) = 0)

include hw in
theorem volume_global
    (hd : (basis F i).det (fun j => sumPeriods F (globalValues F) i (w j)) ≠ 0)
    (q : ℚ) (hq : q ≠ 0)
    (hz : dedekindZeta F (↑(i+2:ℕ)) = (((q:ℝ) * PeriodCriterion.scale F (i+2) *
      (basis F i).det (fun j => sumPeriods F (globalValues F) i (w j)) : ℝ) : ℂ)) :
    R.volume F i := by
  let T := R.diagram F i
  let U := T.comparison F i
  have hc : (fun j => U.r ((1:ℝ) ⊗ₜ[ℚ] U.k j)) =
      (fun j => T.reg (T.k j)) := funext fun j => (T.extend F i).choose_spec (T.k j)
  have hb : R.volume F i ↔ U.covolume F (globalValues F) i := by
    rw [R.volume_iff F i]
    unfold Comparison.covolume
    rw [hc]
    rfl
  rw [hb,U.covolume_iff_cycles F i _ w hw hd]
  let c : ℚ := ((i+1).factorial : ℚ)^Fintype.card (Place F (i+2))
  have hn : c ≠ 0 := pow_ne_zero _ (by exact_mod_cast (Nat.factorial_pos (i+1)).ne')
  have eq : (basis F i).det (fun j => ((i+1).factorial:ℝ) •
      sumPeriods F (globalValues F) i (w j)) =
      (c:ℝ) * (basis F i).det (fun j => sumPeriods F (globalValues F) i (w j)) := by
    rw [IntegralCycles.det_scaled (basis F i) _ (fun _ => ((i+1).factorial:ℝ)),
      Finset.prod_const,Finset.card_univ]
    simp only [c,Rat.cast_pow,Rat.cast_natCast]
  refine ⟨q/c,div_ne_zero hq hn,?_⟩
  rw [eq,hz,Complex.ofReal_re,Rat.cast_div]
  have hn' : (c:ℝ) ≠ 0 := Rat.cast_ne_zero.mpr hn
  field_simp

include hw in
theorem volume_unit
    (hu : ∀ j, sumPeriods F (globalValues F) i (w j) = classicalColumn F i (w j))
    (hd : (basis F i).det (fun j => classicalColumn F i (w j)) ≠ 0)
    (q : ℚ) (hq : q ≠ 0)
    (hz : dedekindZeta F (↑(i+2:ℕ)) = (((q:ℝ) * PeriodCriterion.scale F (i+2) *
      (basis F i).det (fun j => classicalColumn F i (w j)) : ℝ) : ℂ)) :
    R.volume F i := by
  refine volume_global F i w R hw ?_ q hq ?_
  · rwa [funext hu]
  · rwa [funext hu]

end GoncharovCut.Presentation.Spec
open GoncharovCut.Presentation.Spec
#print axioms volume_global
#print axioms volume_unit
