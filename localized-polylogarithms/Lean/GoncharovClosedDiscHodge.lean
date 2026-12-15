import GoncharovClosedDiscComplex
import GoncharovHodgeValues
import ZagierRadial

/-!
# From an open-disc complex Hodge formula to global values

The only analytic condition beyond the literal open-disc formula is a
radial limit at unit arguments other than 1. There is no continuation
assumption on the polylogarithm series outside the disc. We prove the
limit of the normalized formula and use the formal inversion identity.
-/
noncomputable section
open scoped Classical Topology
open Goncharov GoncharovPeriod GoncharovPeriod.KRS ZagierIntegral Filter
namespace GoncharovCut.Presentation.Spec
set_option maxHeartbeats 4800000
set_option synthInstance.maxHeartbeats 420000
set_option synthInstance.maxSize 860
set_option maxRecDepth 4100

theorem triangularValue_continuous (j : ℕ) :
    ContinuousOn (triangularValue j) {z : ℂ | z ≠ 0 ∧ z ≠ 1} := by
  unfold triangularValue BBDR.lowerLogSum
  refine (globalPeriod_continuous (show 1 < j+2 by omega)).add ?_
  apply continuousOn_finset_sum
  intro k hk
  have hkj := (Finset.mem_Icc.mp (Finset.mem_filter.mp hk).1).2
  have hl : ContinuousOn (fun z : ℂ => Real.log ‖z‖) {z | z ≠ 0 ∧ z ≠ 1} :=
    continuous_norm.continuousOn.log fun _ hz => norm_ne_zero_iff.mpr hz.1
  exact (continuousOn_const.mul (globalPeriod_continuous (show 1 < j+2-k by omega))).mul
    (hl.pow k)

private theorem radial_inside {z : ℂ} (hz : ‖z‖ = 1) :
    ∀ᶠ r : ℝ in 𝓝[<] 1, (r:ℂ) * z ≠ 0 ∧ ‖(r:ℂ) * z‖ < 1 := by
  have hr : ∀ᶠ r : ℝ in 𝓝[<] 1, 0 < r :=
    (eventually_gt_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds
  filter_upwards [hr,self_mem_nhdsWithin] with r hr hr'
  have hn : ‖(r:ℂ)*z‖ = r := by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr,hz,mul_one]
  exact ⟨norm_pos_iff.mp (hn.symm ▸ hr : 0 < ‖(r:ℂ)*z‖),hn.trans_lt hr'⟩

theorem normalized_radial (j : ℕ) {z : ℂ} (hz : ‖z‖ = 1) (h1 : z ≠ 1) :
    Tendsto (fun r : ℝ => normalized (j+2) ((r:ℂ)*z)) (𝓝[<] 1) (𝓝 (normalized (j+2) z)) := by
  have h0 := norm_ne_zero_iff.mp (hz.trans_ne one_ne_zero)
  have hl : Tendsto (fun r : ℝ => (r:ℂ)*z) (𝓝[<] 1) (𝓝[{w | w ≠ 0 ∧ w ≠ 1}] z) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · have hc : Continuous (fun r : ℝ => (r:ℂ)*z) := by fun_prop
      simpa only [Complex.ofReal_one,one_mul] using
        ((hc.tendsto 1).mono_left (nhdsWithin_le_nhds (s := Set.Iio 1)))
    filter_upwards [radial_inside hz] with r hr
    exact ⟨hr.1,fun e => hr.2.ne ((congrArg norm e).trans norm_one)⟩
  rw [← global_normalized j z hz.le]
  refine (((triangularValue_continuous j z ⟨h0,h1⟩).tendsto.comp hl)).congr' ?_
  filter_upwards [radial_inside hz] with r hr
  exact global_normalized j _ hr.2.le

variable (i : ℕ) (a : ℕ → ℝ) (P : ComplexPeriods)

/-- Raw scalar Hodge formula only for classical symbols in the punctured
open unit disc and only for weights at least four. -/
def ComplexOpenFormula : Prop :=
  ∀ j, 4 ≤ j+2 → j ≤ i → a (j+2) ≠ 0 ∧ ∀ z : ℂ, z ≠ 0 → ‖z‖ < 1 →
    (P j ((formal ℂ).poly (j+2) z) : ℂ) = literal (j+2) (a (j+2)) z

def ComplexRadial : Prop :=
  ∀ j, 4 ≤ j+2 → j ≤ i → ∀ z : ℂ, ‖z‖ = 1 → z ≠ 1 →
    Tendsto (fun r : ℝ => P j ((formal ℂ).poly (j+2) ((r:ℂ)*z))) (𝓝[<] 1)
      (𝓝 (P j ((formal ℂ).poly (j+2) z)))

def scaleComplex : ComplexPeriods := fun j => (lead (j+2) (a (j+2))).re⁻¹ • P j

/-- The direct variant takes the literal Hodge formula on the closed
disc, excluding the two degenerate arguments. No limit input is needed. -/
def ComplexClosedFormula : Prop :=
  ∀ j, 4 ≤ j+2 → j ≤ i → a (j+2) ≠ 0 ∧ ∀ z : ComplexDisc,
    (P j ((formal ℂ).poly (j+2) z.val) : ℂ) = literal (j+2) (a (j+2)) z.val

theorem complex_literal_values (hc : ComplexClosedFormula i a P) :
    ComplexDiscValues i (scaleComplex a P) := by
  intro j hn hj z
  obtain ⟨ha,hp⟩ := hc j hn hj
  change (lead (j+2) (a (j+2))).re⁻¹ * P j ((formal ℂ).poly (j+2) z.val) = _
  apply coordinate (by omega) ha
  rw [hp z,literal_eq (by omega)]

theorem complex_literal_global (F : Type) [Field F] [NumberField F]
    (hc : ComplexClosedFormula i a P) :
    GlobalValues F i (complexCoordinates F (scaleComplex a P)) :=
  complex_global_values i F _ (complex_literal_values i a P hc)

theorem complex_closed_values (ho : ComplexOpenFormula i a P) (hr : ComplexRadial i P) :
    ComplexDiscValues i (scaleComplex a P) := by
  intro j hn hj z
  obtain ⟨ha,hp⟩ := ho j hn hj
  have hv (w : ℂ) (h0 : w ≠ 0) (hw : ‖w‖ < 1) :
      (lead (j+2) (a (j+2))).re⁻¹ * P j ((formal ℂ).poly (j+2) w) =
      normalized (j+2) w := by
    apply coordinate (by omega) ha
    rw [hp w h0 hw,literal_eq (by omega)]
  rcases z.property.2.2.eq_or_lt with hz|hz
  · refine tendsto_nhds_unique ((hr j hn hj _ hz z.property.2.1).const_mul
      ((lead (j+2) (a (j+2))).re⁻¹)) ((normalized_radial j hz z.property.2.1).congr' ?_)
    filter_upwards [radial_inside hz] with r h
    exact (hv _ h.1 h.2).symm
  exact hv _ z.property.1 hz

theorem complex_global_hodge (F : Type) [Field F] [NumberField F]
    (ho : ComplexOpenFormula i a P) (hr : ComplexRadial i P) :
    GlobalValues F i (complexCoordinates F (scaleComplex a P)) :=
  complex_global_values i F _ (complex_closed_values i a P ho hr)

theorem complex_scale_higher (F : Type) [Field F] [NumberField F] (j : ℕ) (hn : 4 ≤ j+2) :
    complexCoordinates F (scaleComplex a P) j = rescale F a (complexCoordinates F P) j := by
  ext x σ
  rw [rescale,complexCoordinates,complexCoordinates,if_pos hn,if_pos hn]
  rfl

end GoncharovCut.Presentation.Spec
open GoncharovCut.Presentation.Spec
#print axioms triangularValue_continuous
#print axioms normalized_radial
#print axioms complex_literal_values
#print axioms complex_literal_global
#print axioms complex_closed_values
#print axioms complex_global_hodge
#print axioms complex_scale_higher
