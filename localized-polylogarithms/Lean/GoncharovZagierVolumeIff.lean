import GoncharovZagierInputs

/-!
# The two volume identities on a common family of cycles

Any family of integral cycles with independent periods gives a rational
basis in each comparison target. Their regulator columns agree, including
the factorial. Rational changes of basis therefore identify the two volume
conditions without requiring an identification of the target spaces.
-/
noncomputable section
open scoped Classical TensorProduct
open Module NumberField PeriodCriterion ZagierIntegral ZagierReference
set_option maxHeartbeats 5500000
set_option synthInstance.maxHeartbeats 470000
set_option synthInstance.maxSize 900
set_option maxRecDepth 4200

variable (F : Type) [Field F] [NumberField F] (i : ℕ)

namespace ZagierIntegral.Comparison

theorem covolume_iff_cycles (v : Values F) (T : Comparison F v i)
    (w : Place F (i+2) → FormalZ F) (hw : ∀ j, sumBoundary F v i (w j) = 0)
    (hd : (basis F i).det (fun j => sumPeriods F v i (w j)) ≠ 0) :
    T.covolume F v i ↔
      ∃ a : ℚ, a ≠ 0 ∧ (dedekindZeta F (↑(i+2:ℕ))).re =
        (a:ℝ) * scale F (i+2) * (basis F i).det
          (fun j => ((i+1).factorial:ℝ) • sumPeriods F v i (w j)) := by
  obtain ⟨b,hb⟩ := basis_of_periods F v i (T.ref F v i) w hw hd
  change Basis (Place F (i+2)) ℚ T.K at b
  have hc (j : Place F (i+2)) : T.r ((1:ℝ) ⊗ₜ[ℚ] b j) =
      ((i+1).factorial:ℝ) • sumPeriods F v i (w j) := by
    have he : b j = T.ψ ⟨w j,hw j⟩ := (hb j).trans (T.ref_lift F v i _ _)
    rw [he]
    exact T.reg ⟨w j,hw j⟩
  rw [← funext hc]
  constructor
  · rintro ⟨a,ha,h⟩
    have he := IntegralCycles.regulator_change b (basis F i) T.r.toLinearMap T.k
    refine ⟨a * b.det T.k, mul_ne_zero ha (b.isUnit_det T.k).ne_zero,?_⟩
    simp only [LinearEquiv.coe_coe] at he
    rw [h,he,Rat.cast_mul]
    ring
  · rintro ⟨a,ha,h⟩
    have he := IntegralCycles.regulator_change T.k (basis F i) T.r.toLinearMap b
    refine ⟨a * T.k.det b, mul_ne_zero ha (T.k.isUnit_det b).ne_zero,?_⟩
    simp only [LinearEquiv.coe_coe] at he
    rw [h,he,Rat.cast_mul]
    ring

/-- Lower comparison maps alone produce the common determinant. -/
theorem covolume_iff (lower : ∀ j, j < i → Nonempty (Comparison F (globalValues F) j))
    (T U : Comparison F (globalValues F) i) :
    T.covolume F (globalValues F) i ↔ U.covolume F (globalValues F) i := by
  obtain ⟨w,hw,_,hd⟩ := integral_rank F (globalValues F) i one_pos
    (ZagierComparison.independence F i one_pos) (global_agrees F i 1)
    (Zagier.lower_rational F i lower)
  exact (T.covolume_iff_cycles F i _ w hw hd).trans (U.covolume_iff_cycles F i _ w hw hd).symm

end ZagierIntegral.Comparison

namespace GoncharovCut.Presentation.Spec

private theorem bbdr_covolume (R : BBDR.Input F i) :
    R.volume F i ↔ ((R.diagram F i).comparison F i).covolume F (globalValues F) i := by
  let T := R.diagram F i
  have hc : (fun j => (T.comparison F i).r ((1:ℝ) ⊗ₜ[ℚ] (T.comparison F i).k j)) =
      (fun j => T.reg (T.k j)) := funext fun j => (T.extend F i).choose_spec (T.k j)
  rw [R.volume_iff F i]
  change T.borel F i ↔ (T.comparison F i).covolume F (globalValues F) i
  unfold Comparison.covolume
  rw [hc]
  rfl

theorem volume_iff_primitive (p : Periods F) (h : GlobalValues F i p) (hb : PrimitiveBound F i)
    (R : BBDR.Input F i) : R.volume F i ↔ PrimitiveVolume F i p := by
  refine (bbdr_covolume F i R).trans ((Comparison.covolume_iff F i
    (lowerComparisons F i p h hb) _ (zagierComparison F i p h hb)).trans ?_)
  refine ⟨fun hv => ?_,zagierVolume F i p h hb⟩
  exact ⟨(global_periods F i p h hb i le_rfl).choose,
    (comparison_covolume_iff F i p _ _ _).mp hv⟩

theorem volume_iff_law (p : Periods F) (h : GlobalValues F i p) (hb : PrimitiveBound F i)
    (R : BBDR.Input F i) : R.volume F i ↔ VolumeLaw F i :=
  (volume_iff_primitive F i p h hb R).trans (volume_law_iff F i p h hb).symm

end GoncharovCut.Presentation.Spec
open GoncharovCut.Presentation.Spec
#print axioms ZagierIntegral.Comparison.covolume_iff_cycles
#print axioms ZagierIntegral.Comparison.covolume_iff
#print axioms volume_iff_primitive
#print axioms volume_iff_law
