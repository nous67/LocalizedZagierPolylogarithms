import GoncharovKRSScale
import ZagierManuscript

/-!
# Normalizing the two external regulator equalities

Use Zagier's normalization of the Borel columns, as in KRS (26).
Proposition 7.15 compares the unnormalized period columns with those
columns up to a rational multiple of λ π^(n-1). The scalar present on
the classical symbols is computed independently in GoncharovKRSScale.
Only the algebraic consequences of the two comparisons are proved here.
-/
noncomputable section
open scoped Classical TensorProduct
open NumberField GoncharovPeriod GoncharovPeriod.KRS ZagierIntegral PeriodCriterion
namespace GoncharovCut.Presentation.Spec
set_option maxHeartbeats 5100000
set_option synthInstance.maxHeartbeats 470000
set_option synthInstance.maxSize 880
set_option maxRecDepth 4000

variable (F : Type) [Field F] [NumberField F] (i : ℕ) (a : ℕ → ℝ) (p : Periods F)
    (b : Module.Basis (Place F (i+2)) ℚ (LinearMap.ker (primitiveCut F i)))
    (B : Place F (i+2) → Reg F i)

/-- Proportionality on one primitive basis, in the normalization of
KRS Proposition 7.15 with the double-prime Borel regulator. -/
def BorelComparison : Prop :=
  a (i+2) ≠ 0 ∧ ∃ u : ℚ, u ≠ 0 ∧ ∀ j,
    p i (b j).val = ((u:ℝ) * (a (i+2) * Real.pi ^ (i+2-1))) • B j

def BorelValue : Prop :=
  ∃ v : ℚ, v ≠ 0 ∧ (dedekindZeta F (↑(i+2:ℕ))).re =
    (v:ℝ) * PeriodCriterion.scale F (i+2) * (basis F i).det B

theorem scaled_columns (h : BorelComparison F i a p b B) :
    ∃ q : ℚ, q ≠ 0 ∧ ∀ j, rescale F a p i (b j).val = (q:ℝ) • B j := by
  obtain ⟨ha,u,hu,h⟩ := h
  obtain ⟨c,hc,he⟩ := lead_rational (show 2 ≤ i+2 by omega) (a (i+2))
  refine ⟨u / c,div_ne_zero hu hc,fun j => ?_⟩
  rw [rescale,LinearMap.smul_apply,h j,smul_smul,he,Rat.cast_div]
  have hc' : (c:ℝ) ≠ 0 := Rat.cast_ne_zero.mpr hc
  have hx : a (i+2) * Real.pi ^ (i+2-1) ≠ 0 := mul_ne_zero ha (pow_ne_zero _ Real.pi_ne_zero)
  congr 1
  have hm := mul_ne_zero hc' hx
  rw [inv_mul_eq_div]
  exact (div_eq_div_iff hm hc').mpr (by ring)

theorem volume_from_borel (h : BorelComparison F i a p b B) (hv : BorelValue F i B) :
    PrimitiveVolume F i (rescale F a p) := by
  obtain ⟨q,hq,he⟩ := scaled_columns F i a p b B h
  obtain ⟨v,hv,hz⟩ := hv
  let d := Fintype.card (Place F (i+2))
  refine ⟨b,v / q^d,div_ne_zero hv (pow_ne_zero _ hq),?_⟩
  rw [hz,funext he,IntegralCycles.det_scaled (basis F i) B (fun _ => (q:ℝ)),
    Finset.prod_const,Finset.card_univ,Rat.cast_div,Rat.cast_pow]
  have hq' : (q:ℝ)^d ≠ 0 := pow_ne_zero _ (Rat.cast_ne_zero.mpr hq)
  change _ = (v:ℝ) / (q:ℝ)^d * PeriodCriterion.scale F (i+2) *
    ((q:ℝ)^d * (basis F i).det B)
  field_simp

theorem both_from_borel (R : BBDR.Input F i) {η : ℝ} (hη : 0 < η)
    (hg : GlobalValues F i (rescale F a p)) (hb : PrimitiveBound F i)
    (h : BorelComparison F i a p b B) (hv : BorelValue F i B) :
    Claim F i η ∧ BBDR.Manuscript F i R η :=
  BBDR.both_from_tests F i R η hη ((global_iff F i).mpr ⟨_,hg⟩) hb
    ((volume_law_iff F i _ hg hb).mpr (volume_from_borel F i a p b B h hv))

end GoncharovCut.Presentation.Spec
#print axioms GoncharovCut.Presentation.Spec.scaled_columns
#print axioms GoncharovCut.Presentation.Spec.volume_from_borel
#print axioms GoncharovCut.Presentation.Spec.both_from_borel
