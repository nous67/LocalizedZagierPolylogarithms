import GoncharovCircle
import GoncharovFromCitations

/-!
# Exactly which Hodge values are needed

The all-argument version splits into an open-disc formula and the Fourier
boundary values. For depth on a number field it suffices to have the
literal identity in the open ball of radius one quarter about one half
in weights at least four. No circle or continuity input is used by the
latter result.
-/
noncomputable section
open scoped Classical
open Goncharov GoncharovPeriod GoncharovPeriod.KRS ZagierIntegral
namespace GoncharovCut.Presentation.Spec
set_option maxHeartbeats 4700000
set_option synthInstance.maxHeartbeats 430000
set_option synthInstance.maxSize 900
set_option maxRecDepth 4400

variable (i : ℕ) (a : ℕ → ℝ) (P : ComplexPeriods)

/-- In this condition the period is written in real coordinates. The
leading scale incorporates the phase and the leading binomial factor. -/
def ComplexCircleFormula : Prop :=
  ∀ j, 4 ≤ j+2 → j ≤ i → ∀ θ : ℝ, Complex.exp ((θ:ℂ) * Complex.I) ≠ 1 →
    P j ((formal ℂ).poly (j+2) (Complex.exp ((θ:ℂ) * Complex.I))) =
    (lead (j+2) (a (j+2))).re * circleSeries (j+2) θ

theorem closed_of_open_circle (ho : ComplexOpenFormula i a P)
    (hc : ComplexCircleFormula i a P) : ComplexClosedFormula i a P := by
  intro j hn hj
  obtain ⟨ha,hp⟩ := ho j hn hj
  refine ⟨ha,fun z => ?_⟩
  rcases z.property.2.2.eq_or_lt with hz | hz
  · have he : Complex.exp ((z.val.arg:ℂ) * Complex.I) = z.val := by
      simpa only [hz,Complex.ofReal_one,one_mul] using Complex.norm_mul_exp_arg_mul_I z.val
    have hb := hc j hn hj z.val.arg (he.trans_ne z.property.2.1)
    rw [he] at hb
    have hs := literal_circle (show 2 ≤ j+2 by omega) (a (j+2)) z.val.arg
    rw [he] at hs
    rw [hs,hb,Complex.ofReal_mul,lead_real (show 2 ≤ j+2 by omega)]
  exact hp z.val z.property.1 hz

theorem closed_iff_open_circle :
    ComplexClosedFormula i a P ↔ ComplexOpenFormula i a P ∧ ComplexCircleFormula i a P := by
  refine ⟨fun h => ⟨?_,?_⟩,fun h => closed_of_open_circle i a P h.1 h.2⟩
  · intro j hn hj
    refine ⟨(h j hn hj).1,fun z h0 hz => ?_⟩
    have h1 : z ≠ 1 := fun e => hz.ne (by rw [e, norm_one])
    exact (h j hn hj).2 ⟨z,h0,h1,hz.le⟩
  intro j hn hj θ h1
  have he := Complex.norm_exp_ofReal_mul_I θ
  have h0 := norm_ne_zero_iff.mp (he.trans_ne one_ne_zero)
  have hx : (P j ((formal ℂ).poly (j+2) (Complex.exp ((θ:ℂ) * Complex.I))) : ℂ) =
      literal (j+2) (a (j+2)) (Complex.exp ((θ:ℂ) * Complex.I)) :=
    (h j hn hj).2 ⟨_,h0,h1,he.le⟩
  apply Complex.ofReal_injective
  rw [hx,literal_circle (show 2 ≤ j+2 by omega),Complex.ofReal_mul,
    lead_real (show 2 ≤ j+2 by omega)]

/-- The local alternative tests the scalar period only on a single
complex neighbourhood of the common centre. -/
def ComplexWindowFormula : Prop :=
  ∀ j, 4 ≤ j+2 → j ≤ i → a (j+2) ≠ 0 ∧ ∀ z : ℂ, ‖z-1/2‖ < 1/4 →
    (P j ((formal ℂ).poly (j+2) z) : ℂ) = literal (j+2) (a (j+2)) z

theorem window_of_open (ho : ComplexOpenFormula i a P) : ComplexWindowFormula i a P := by
  intro j hn hj
  obtain ⟨ha,hp⟩ := ho j hn hj
  refine ⟨ha,fun z hz => ?_⟩
  have he := abs_lt.mp (lt_of_le_of_lt (abs_norm_sub_norm_le z (1/2:ℂ)) hz)
  rw [show ‖(1/2:ℂ)‖ = 1/2 by norm_num] at he
  exact hp z (norm_pos_iff.mp (by linarith)) (by linarith)

variable (F : Type) [Field F] [NumberField F] (η : ℝ)

theorem global_of_open_circle (ho : ComplexOpenFormula i a P)
    (hc : ComplexCircleFormula i a P) :
    GlobalValues F i (complexCoordinates F (scaleComplex a P)) :=
  complex_literal_global i a P F (closed_of_open_circle i a P ho hc)

theorem values_of_window (hw : ComplexWindowFormula i a P) :
    SymbolValues F i η (complexCoordinates F (scaleComplex a P)) := by
  intro j hj x σ
  by_cases hn : 4 ≤ j+2
  · obtain ⟨ha,hp⟩ := hw j hn hj
    rw [complexCoordinates,if_pos hn]
    change (lead (j+2) (a (j+2))).re⁻¹ *
        P j (embedFormal σ.val.embedding ((formal F).poly (j+2) x.val)) = _
    rw [embedFormal_poly]
    apply coordinate (by omega) ha
    rw [hp _ ((x.property σ.val).trans_le (min_le_right η _)),literal_eq (by omega)]
  rw [complexCoordinates,if_neg hn]
  exact global_local F 1 η _ (GoncharovBW.pair_global_values F) j (by omega) x σ

theorem functional_of_window (hw : ComplexWindowFormula i a P) :
    FunctionalEquation F i η :=
  (functional_iff_relations F i η).mpr ((relationTest_iff F i η).mpr
    ⟨_,values_of_window i a P F η hw⟩)

theorem depth_of_window (hη : 0 < η) (hw : ComplexWindowFormula i a P)
    (hb : PrimitiveBound F i) : Claim F i η :=
  depth_from_arithmetic F i η hη (functional_of_window i a P F η hw) hb

theorem depth_of_open (hη : 0 < η) (ho : ComplexOpenFormula i a P)
    (G : GradedComparison F i) : Claim F i η :=
  depth_of_window i a P F η hη (window_of_open i a P ho) (rank_from_citations F i G)

end GoncharovCut.Presentation.Spec
open GoncharovCut.Presentation.Spec
#print axioms closed_of_open_circle
#print axioms closed_iff_open_circle
#print axioms window_of_open
#print axioms global_of_open_circle
#print axioms values_of_window
#print axioms functional_of_window
#print axioms depth_of_window
#print axioms depth_of_open
