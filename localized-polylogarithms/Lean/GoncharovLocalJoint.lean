import GoncharovLocalRank
import GoncharovZagierVolumeIff
import GoncharovZagierEquiv

/-!
# Joint theorem using only relations supported inside the window

A common basis makes a single volume equality sufficient. This route
does not require any identification of the values of the period map
on classical symbols outside the window. The comparison with a named
regulator, when requested, still uses the full top-weight input.
-/
noncomputable section
open scoped Classical TensorProduct
open Module NumberField PeriodCriterion GoncharovPeriod ZagierIntegral ZagierReference
namespace GoncharovCut.Presentation.Spec
set_option maxHeartbeats 5800000
set_option synthInstance.maxHeartbeats 450000
set_option synthInstance.maxSize 900
set_option maxRecDepth 4200

variable (F : Type) [Field F] [NumberField F] (i : ℕ) (η : ℝ)
    (w : Place F (i+2) → FormalZ F)

def ValueAt : Prop :=
  ∃ q : ℚ, q ≠ 0 ∧ dedekindZeta F (↑(i+2:ℕ)) =
    (((q:ℝ) * PeriodCriterion.scale F (i+2) * (basis F i).det
      (fun j => classicalColumn F i (w j)) : ℝ) : ℂ)

theorem value_iff_real :
    ValueAt F i w ↔ ∃ q : ℚ, q ≠ 0 ∧ (dedekindZeta F (↑(i+2:ℕ))).re =
      (q:ℝ) * PeriodCriterion.scale F (i+2) * (basis F i).det (fun j => classicalColumn F i (w j)) := by
  constructor
  · rintro ⟨q,hq,he⟩
    exact ⟨q,hq,congrArg Complex.re he⟩
  · rintro ⟨q,hq,he⟩
    exact ⟨q,hq,(ofReal_zeta F i).symm.trans (congrArg Complex.ofReal he)⟩

theorem volume_iff_value (R : BBDR.Input F i)
    (hw : ∀ j, sumBoundary F (globalValues F) i (w j) = 0)
    (hl : ∀ j, Supported F η (w j))
    (hd : (basis F i).det (fun j => classicalColumn F i (w j)) ≠ 0) :
    R.volume F i ↔ ValueAt F i w := by
  let T := R.diagram F i
  let U := T.comparison F i
  have hc : (fun j => U.r ((1:ℝ) ⊗ₜ[ℚ] U.k j)) =
      (fun j => T.reg (T.k j)) := funext fun j => (T.extend F i).choose_spec (T.k j)
  have hb : R.volume F i ↔ U.covolume F (globalValues F) i := by
    rw [R.volume_iff F i]
    unfold Comparison.covolume
    rw [hc]
    rfl
  have heq : (fun j => sumPeriods F (globalValues F) i (w j)) =
      (fun j => classicalColumn F i (w j)) :=
    funext fun j => classical_eq F (globalValues F) i (global_agrees F i η) _ (hl j)
  have hd' : (basis F i).det (fun j => sumPeriods F (globalValues F) i (w j)) ≠ 0 := by
    rwa [heq]
  rw [hb,U.covolume_iff_cycles F i _ w hw hd',value_iff_real]
  let c : ℚ := ((i+1).factorial : ℚ)^Fintype.card (Place F (i+2))
  have hn : c ≠ 0 := pow_ne_zero _ (by exact_mod_cast (Nat.factorial_pos (i+1)).ne')
  have eq : (basis F i).det (fun j => ((i+1).factorial:ℝ) •
      sumPeriods F (globalValues F) i (w j)) =
      (c:ℝ) * (basis F i).det (fun j => classicalColumn F i (w j)) := by
    rw [IntegralCycles.det_scaled (basis F i) _ (fun _ => ((i+1).factorial:ℝ)),
      Finset.prod_const,Finset.card_univ,heq]
    simp only [c,Rat.cast_pow,Rat.cast_natCast]
  rw [eq]
  constructor
  · rintro ⟨a,ha,h⟩
    refine ⟨a*c,mul_ne_zero ha hn,?_⟩
    rw [h,Rat.cast_mul]
    ring
  · rintro ⟨a,ha,h⟩
    refine ⟨a/c,div_ne_zero ha hn,?_⟩
    rw [h,Rat.cast_div]
    have hn' : (c:ℝ) ≠ 0 := Rat.cast_ne_zero.mpr hn
    field_simp

variable (p : Periods F) (hp : PeriodInput F i η p) (hη : 0 < η)

theorem primitive_iff_value (b : Basis (Place F (i+2)) ℚ (LinearMap.ker (primitiveCut F i)))
    (he : ∀ j, p i (b j).val = classicalColumn F i (w j)) :
    PrimitiveVolume F i p ↔ ValueAt F i w := by
  rw [value_iff_real,← funext he]
  exact ⟨fun hv => volume_at_basis F i p hv b,fun h => ⟨b,h⟩⟩

include hp hη
theorem local_volume_iff (R : BBDR.Input F i) :
    R.volume F i ↔ PrimitiveVolume F i p := by
  obtain ⟨v,hw,hl,hd,b,hb⟩ := supported_basis F i η p hp hη
  exact (volume_iff_value F i η v R hw hl hd).trans
    (primitive_iff_value F i v p b (fun j => (hb j).2)).symm

theorem local_joint (hv : PrimitiveVolume F i p) :
    Claim F i η ∧ ∃ v : Place F (i+2) → FormalZ F,
      (∀ j, sumBoundary F (globalValues F) i (v j) = 0) ∧ (∀ j, Supported F η (v j)) ∧
      (basis F i).det (fun j => classicalColumn F i (v j)) ≠ 0 ∧ ValueAt F i v ∧
      ∃ b : Basis (Place F (i+2)) ℚ (LinearMap.ker (primitiveCut F i)),
        ∀ j, (b j).val = toFormal F i (v j) ∧
          p i (b j).val = classicalColumn F i (v j) := by
  obtain ⟨v,hw,hl,hd,b,hb⟩ := supported_basis F i η p hp hη
  exact ⟨depth_from_periods F i η hη p hp,v,hw,hl,hd,
    (primitive_iff_value F i v p b (fun j => (hb j).2)).mp hv,b,hb⟩

omit hp in
theorem both_local (R : BBDR.Input F i) (he : FunctionalEquation F i η)
    (hb : PrimitiveBound F i) (hv : R.volume F i) :
    Claim F i η ∧ BBDR.Manuscript F i R η := by
  obtain ⟨q,hq⟩ := (arithmetic_iff_periods F i η hη).mp ⟨he,hb⟩
  obtain ⟨hc,v,hw,hl,hd,hz,_⟩ := local_joint F i η q hq hη
    ((local_volume_iff F i η q hq hη R).mp hv)
  exact ⟨hc,BBDR.manuscript_of_columns F i R η v hw hl hd hz⟩

omit hp in
theorem manuscript_from_lower (R : BBDR.Input F i)
    (lower : ∀ j, j < i → FunctionalEquation F j η ∧ PrimitiveBound F j)
    (hv : R.volume F i) : BBDR.Manuscript F i R η := by
  obtain ⟨v,hw,hl,hd⟩ := local_lower_only F i η hη lower
  exact BBDR.manuscript_of_columns F i R η v hw hl hd
    ((volume_iff_value F i η v R hw hl hd).mp hv)

end GoncharovCut.Presentation.Spec
open GoncharovCut.Presentation.Spec
#print axioms value_iff_real
#print axioms volume_iff_value
#print axioms primitive_iff_value
#print axioms local_volume_iff
#print axioms local_joint
#print axioms both_local
#print axioms manuscript_from_lower
