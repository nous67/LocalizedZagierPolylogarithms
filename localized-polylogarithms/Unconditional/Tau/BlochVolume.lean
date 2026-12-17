import Fourfold
import Results

/-!
# The remaining weight-two special value problem

Over every number field, an unrestricted determinant, a determinant in
any prescribed window, and a leading coefficient computed on Tau Ceti's
exterior Bloch group are equivalent. No regulator rank or lattice assumption
occurs in these equivalences. The volume equality itself remains to be proved
in general.
-/
noncomputable section
namespace ZagierBridge.Bloch
open TauCeti TauCeti.LFunctions NumberField Eisenstein Compare BBDR.PeriodDescent
open scoped Classical
set_option maxHeartbeats 3000000
set_option maxRecDepth 4200

variable (F : Type) [Field F] [NumberField F]

def regulator : preBloch F →+ (Place F 2 → ℝ) :=
  AddMonoidHom.pi fun v => (realization v.val.embedding).choose

omit [NumberField F] in
theorem regulator_symbol (x : F) (v : Place F 2) :
    regulator F (preBlochSymbol x) v = TauCeti.Polylog.blochWigner (v.val.embedding x) :=
  ((realization v.val.embedding).choose_spec x).trans (corrected_two _)

omit [NumberField F] in
theorem regulator_class (w : FormalZ F) :
    regulator F (classOf F w) = column F 2 w := by
  funext v
  simp only [classOf_apply,map_sum,map_zsmul,Finset.sum_apply,Pi.smul_apply,regulator_symbol,
    column,corrected_two]

abbrev Frame := Place F 2 → ↥(exteriorBlochGroup F)

def volume (b : Frame F) : ℝ :=
  (ZagierIntegral.basis F 0).det (fun j => regulator F (b j).val)

/-- This is the outstanding arithmetic assertion in weight two. -/
def LeadingValue : Prop :=
  ∃ b : Frame F, CoefficientVolume F 2 (dedekindZetaCLeadingCoeff F 2) (volume F b)

theorem four_columns {η : ℝ} (hη : 0 < η) (b : Frame F) :
    ∃ w : Place F 2 → FormalZ F,
      (∀ j, ZagierIntegral.sumBoundary F (ZagierIntegral.globalValues F) 0 (w j) = 0) ∧
      (∀ j a, a ∈ (w j).support → region F η a.val) ∧
      (∀ j, classOf F (w j) = (4:ℕ) • (b j).val) ∧
      (ZagierIntegral.basis F 0).det (fun j => ZagierIntegral.classicalColumn F 0 (w j)) =
        (4:ℝ) ^ places F 2 * volume F b := by
  choose w hs he using fun j => Signs.four_class F hη (b j).val
  refine ⟨w,?_,hs,he,?_⟩
  · intro j
    rw [boundary_two,← class_mem,he]
    exact (exteriorBlochGroup F).nsmul_mem (b j).property 4
  · have hc (j : Place F 2) :
        ZagierIntegral.classicalColumn F 0 (w j) = (4:ℝ) • regulator F (b j).val := by
      rw [window_column 0 _ (hs j)]
      change column F 2 (w j) = _
      rw [← regulator_class,he,map_nsmul]
      norm_cast
    rw [funext hc]
    simpa only [Finset.prod_const,Finset.card_univ,smul_eq_mul,places,volume] using
      (ZagierIntegral.basis F 0).det.map_smul_univ (fun _ => (4:ℝ))
        (fun j => regulator F (b j).val)

theorem of_leading {η : ℝ} (hη : 0 < η) (h : LeadingValue F) : WindowValue F 0 η := by
  obtain ⟨b,hb⟩ := h
  obtain ⟨w,hw,hs,_,he⟩ := four_columns F hη b
  have hv := (volume_iff F (n := 2) le_rfl _).mpr hb
  obtain ⟨hd,q,hq,hz⟩ := from_volume F (n := 2) le_rfl hv
  refine ⟨w,hw,hs,?_⟩
  rw [he]
  refine ⟨mul_ne_zero (by positivity) hd,q / 4 ^ places F 2,div_ne_zero hq (by positivity),?_⟩
  change dedekindZeta F (↑(2:ℕ)) = _
  rw [hz,Rat.cast_div,Rat.cast_pow,Rat.cast_ofNat]
  change (((q:ℝ) * scale F 2 * volume F b : ℝ) : ℂ) =
    ((((q:ℝ) / 4 ^ places F 2) * scale F 2 * (4 ^ places F 2 * volume F b) : ℝ) : ℂ)
  congr 1
  field_simp

theorem of_global (h : GlobalValue F 0) : LeadingValue F := by
  obtain ⟨z,_,q,hq,he⟩ := h
  let b : Frame F := fun j => ⟨classOf F (z j).val,
    (class_mem _).mpr ((boundary_two _).mp (z j).property)⟩
  have e : volume F b = det F 0 z := by
    exact congrArg (ZagierIntegral.basis F 0).det (funext fun j =>
      (regulator_class F (z j).val).trans (global_column_two (z j).val).symm)
  refine ⟨b,(volume_iff F le_rfl _).mp ⟨q,hq,?_⟩⟩
  rw [e]
  change dedekindZeta F (↑(2:ℕ)) = (((q:ℝ) * scale F 2 * det F 0 z : ℝ) : ℂ) at he
  have hs : (Real.sqrt |(discr F : ℝ)| : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr
    (Real.sqrt_pos_of_pos (abs_pos.mpr (Int.cast_ne_zero.mpr (discr_ne_zero F)))).ne'
  rw [scale,← mul_div_assoc,div_mul_eq_mul_div,Complex.ofReal_div,eq_div_iff hs] at he
  exact he

theorem of_window {η : ℝ} (h : WindowValue F 0 η) : GlobalValue F 0 := by
  obtain ⟨w,hw,hs,hd,hq⟩ := h
  let z : Tuple F 0 := fun j => ⟨w j,hw j⟩
  have e : det F 0 z = (ZagierIntegral.basis F 0).det
      (fun j => ZagierIntegral.classicalColumn F 0 (w j)) :=
    congrArg (ZagierIntegral.basis F 0).det (funext fun j =>
      (global_column_two (w j)).trans (window_column 0 (w j) (hs j)).symm)
  refine ⟨z,?_⟩
  rw [e]
  exact ⟨hd,hq⟩

theorem global_iff_local {η : ℝ} (hη : 0 < η) :
    GlobalValue F 0 ↔ WindowValue F 0 η :=
  ⟨fun h => of_leading F hη (of_global F h),of_window F⟩

theorem leading_iff_local {η : ℝ} (hη : 0 < η) :
    LeadingValue F ↔ WindowValue F 0 η :=
  ⟨of_leading F hη,fun h => of_global F (of_window F h)⟩

end ZagierBridge.Bloch
#print axioms ZagierBridge.Bloch.regulator_symbol
#print axioms ZagierBridge.Bloch.four_columns
#print axioms ZagierBridge.Bloch.global_iff_local
#print axioms ZagierBridge.Bloch.leading_iff_local
