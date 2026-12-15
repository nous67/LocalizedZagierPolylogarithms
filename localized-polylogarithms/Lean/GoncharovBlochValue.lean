import GoncharovBlochIntegral

/-!
# Unconditional equivalence of localized and unrestricted weight-two values

No dimension bound, K-group comparison or volume hypothesis occurs in this
equivalence. In the forward direction the entries in each column are
multiplied by a single positive integer. This gives the exact change
in the rational multiplier even for the empty matrix.
-/
noncomputable section
open scoped Classical TensorProduct
open Module NumberField PeriodCriterion GoncharovPeriod ZagierIntegral
open GoncharovCut GoncharovCut.Presentation GoncharovCut.Presentation.Spec
namespace GoncharovBloch
set_option maxHeartbeats 4600000
set_option synthInstance.maxHeartbeats 410000
set_option synthInstance.maxSize 860
set_option maxRecDepth 4100

variable (F : Type) [Field F] [NumberField F]

def BlochValue : Prop :=
  ∃ x : Place F 2 → ↥(Bloch F),
    (basis F 0).det (fun j => period F (x j).val) ≠ 0 ∧
    ∃ q : ℚ, q ≠ 0 ∧ dedekindZeta F (↑(0+2:ℕ)) =
      (((q:ℝ) * PeriodCriterion.scale F 2 * (basis F 0).det
        (fun j => period F (x j).val) : ℝ) : ℂ)

def WindowValue (η : ℝ) : Prop :=
  ∃ z : Place F 2 → FormalZ F, (∀ j, sumBoundary F (globalValues F) 0 (z j) = 0) ∧
    (∀ j, Supported F η (z j)) ∧
    (basis F 0).det (fun j => classicalColumn F 0 (z j)) ≠ 0 ∧ ValueAt F 0 z

theorem transport_det (η : ℝ) (hη : 0 < η) (x : Place F 2 → ↥(Bloch F)) :
    ∃ (z : Place F 2 → FormalZ F) (m : ℕ), 0 < m ∧
      (∀ j, sumBoundary F (globalValues F) 0 (z j) = 0) ∧
      (∀ j, Supported F η (z j)) ∧
      (basis F 0).det (fun j => classicalColumn F 0 (z j)) =
        (m:ℝ) * (basis F 0).det (fun j => period F (x j).val) := by
  choose z n hn hs hz he using fun j => GoncharovBloch.local_period F η hη (x j)
  refine ⟨z,∏ j, n j,Finset.prod_pos (fun j _ => hn j),hz,hs,?_⟩
  rw [funext he,IntegralCycles.det_scaled (basis F 0) (fun j => period F (x j).val)
    (fun j => (n j:ℝ)),Nat.cast_prod]

theorem localize_value (η : ℝ) (hη : 0 < η) (hb : BlochValue F) : WindowValue F η := by
  obtain ⟨x,hd,q,hq,hz⟩ := hb
  obtain ⟨z,m,hm,hw,hs,he⟩ := transport_det F η hη x
  have hm' : (m:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  refine ⟨z,hw,hs,he.symm ▸ mul_ne_zero hm' hd,q/(m:ℚ),
    div_ne_zero hq (Nat.cast_ne_zero.mpr hm.ne'),?_⟩
  rw [hz,he,Rat.cast_div,Rat.cast_natCast]
  apply congrArg Complex.ofReal
  change (q:ℝ) * PeriodCriterion.scale F 2 * _ = (q:ℝ) / (m:ℝ) * PeriodCriterion.scale F 2 * _
  field_simp

theorem forget_window (η : ℝ) (hw : WindowValue F η) : BlochValue F := by
  obtain ⟨z,hz,hs,hd,q,hq,he⟩ := hw
  let x : Place F 2 → ↥(Bloch F) := fun j => ⟨_,integral_class F (z j) (hz j)⟩
  have hc : (fun j => period F (x j).val) = (fun j => classicalColumn F 0 (z j)) := by
    funext j
    exact (period_toPre F (z j)).trans
      (classical_eq F (globalValues F) 0 (global_agrees F 0 η) _ (hs j))
  refine ⟨x,?_,q,hq,?_⟩
  · rw [hc]; exact hd
  · rw [hc]; exact he

theorem value_equiv (η : ℝ) (hη : 0 < η) : BlochValue F ↔ WindowValue F η :=
  ⟨localize_value F η hη,forget_window F η⟩

theorem all_windows : BlochValue F ↔ ∀ η : ℝ, 0 < η → WindowValue F η :=
  ⟨fun h η hη => localize_value F η hη h,fun h => forget_window F 1 (h 1 one_pos)⟩

theorem named_two (η : ℝ) (hη : 0 < η) (R : BBDR.Input F 0) (hb : BlochValue F) :
    BBDR.Manuscript F 0 R η := by
  obtain ⟨z,hz,hs,hd,hv⟩ := localize_value F η hη hb
  exact BBDR.manuscript_of_columns F 0 R η z hz hs hd hv

end GoncharovBloch
open GoncharovBloch
#print axioms transport_det
#print axioms localize_value
#print axioms forget_window
#print axioms value_equiv
#print axioms all_windows
#print axioms named_two
