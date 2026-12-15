import GoncharovEdgeComparisonWindow
import GoncharovKRSVolume
import GoncharovZagierTransfer
import ZagierFromPublished

/-!
# A regulator map from the primitive edge and the place comparison

Here r denotes the Borel regulator in Zagier's normalization, written
with a double prime in KRS (26) and Proposition 7.15. The proportionality
hypothesis is on the original edge in the arithmetic coalgebra, before
any cycle is formed, with one scalar for all the places in a weight.

The same functionals H are evaluated on the arithmetic edge and on the
preimages of the classical symbols. To determine their periods globally
we use the literal formula on the closed disc in all weights ≥ 2.
-/
noncomputable section
open scoped Classical TensorProduct
open Module NumberField PeriodCriterion
set_option maxHeartbeats 5800000
set_option synthInstance.maxHeartbeats 470000
set_option synthInstance.maxSize 900
set_option maxRecDepth 4100

namespace GoncharovCut.Presentation.Spec.EdgeRealization
open Goncharov GoncharovPeriod GoncharovPeriod.KRS ZagierIntegral

variable (F : Type) [Field F] [NumberField F]
    (E : ℕ → Type) [∀ n, AddCommGroup (E n)] [∀ n, Module ℚ (E n)]
    (R : EdgeRealization F E) (a : ℕ → ℝ)
    (H : ∀ j, Place F (j+2) → R.C →ₗ[ℚ] ℝ)
    (r : ∀ j, E (j+2) →ₗ[ℚ] Reg F j)

/-- Values only at arguments from the number field, one disc at a time. -/
def ClosedEvaluation : Prop :=
  ∀ j : ℕ, a (j+2) ≠ 0 ∧ ∀ (σ : Place F (j+2)) (x : ClosedArgs F j σ),
    (H j σ (R.ρ.symm ((formal F).poly (j+2) x.val.val,0)) : ℂ) =
      literal (j+2) (a (j+2)) (σ.val.embedding x.val.val)

/-- The comparison at a given weight and a specified rational scalar. -/
def ScalarComparison (j : ℕ) (u : ℚ) : Prop :=
  u ≠ 0 ∧ ∀ (x : E (j+2)) (σ : Place F (j+2)),
    H j σ (R.edge (j+2) x) =
      ((u:ℝ) * (a (j+2) * Real.pi ^ (j+2-1))) * r j x σ

/-- KRS Proposition 7.15 in the coordinates of the chosen places. -/
def BorelProportional : Prop :=
  ∀ j : ℕ, ∃ u : ℚ, ScalarComparison F E R a H r j u

variable (hc : ClosedEvaluation F E R a H)
    (hp : BorelProportional F E R a H r) (hb : ∀ j, BBDR.BorelLaw F j (r j))

include hc in
theorem global_evaluation (i : ℕ) :
    GlobalValues F i (rescale F a (rawCoordinates F E R H)) := by
  intro j _ x σ
  refine closed_extends F j σ
    ((LinearMap.proj σ).comp (rescale F a (rawCoordinates F E R H) j)) ?_ x
  intro y
  change (lead (j+2) (a (j+2))).re⁻¹ *
    H j σ (R.ρ.symm ((formal F).poly (j+2) y.val.val,0)) = _
  apply coordinate (by omega) (hc j).1
  rw [(hc j).2 σ y,literal_eq (by omega)]

include hc in
/-- Calculation at a specified rational scalar, including the sign of
the phase in even weight. -/
theorem normalized_edge_at (j : ℕ) (u : ℚ)
    (hu : ScalarComparison F E R a H r j u) (x : E (j+2)) :
    rescale F a (rawCoordinates F E R H) j ((equivalence F E R j).symm x).val =
      ((↑(u / leadFactor (j+2)) : ℝ)) • r j x := by
  have hn : 2 ≤ j+2 := by omega
  have he := lead_factor hn (a (j+2))
  have hprop := hu.2
  have hraw : rawCoordinates F E R H j ((equivalence F E R j).symm x).val =
      ((u:ℝ) * (a (j+2) * Real.pi ^ (j+2-1))) • r j x := by
    funext σ
    rw [raw_edge,hprop]
    rfl
  rw [rescale,LinearMap.smul_apply,hraw,smul_smul,he,Rat.cast_div]
  have hc' : (leadFactor (j+2):ℝ) ≠ 0 := Rat.cast_ne_zero.mpr (leadFactor_ne_zero hn)
  have hx : a (j+2) * Real.pi ^ (j+2-1) ≠ 0 :=
    mul_ne_zero (hc j).1 (pow_ne_zero _ Real.pi_ne_zero)
  congr 1
  have hm := mul_ne_zero hc' hx
  rw [inv_mul_eq_div]
  exact (div_eq_div_iff hm hc').mpr (by ring)

include hc hp in
/-- After dividing by the real leading coefficient all transcendental
factors cancel. The remaining factor is a single nonzero rational. -/
theorem normalized_edge (j : ℕ) :
    ∃ q : ℚ, q ≠ 0 ∧ ∀ x : E (j+2),
      rescale F a (rawCoordinates F E R H) j ((equivalence F E R j).symm x).val =
        (q:ℝ) • r j x := by
  obtain ⟨u,hu⟩ := hp j
  exact ⟨u / leadFactor (j+2),div_ne_zero hu.1 (leadFactor_ne_zero (by omega)),
    normalized_edge_at F E R a H r hc j u hu⟩

include hc hp hb in
theorem periods_in_image (i : ℕ) : BBDR.ContainsPeriods F i (r i) := by
  let p := rescale F a (rawCoordinates F E R H)
  have hP := global_evaluation F E R a H hc i
  have hRank := rank_from_citations F i (comparison F E R (borelRank_of_volume F E r hb) i)
  intro z
  let x := cycleMap F i p hP hRank z
  obtain ⟨q,_,hq⟩ := normalized_edge F E R a H r hc hp i
  refine ⟨q • equivalence F E R i x,?_⟩
  have hh := hq (equivalence F E R i x)
  rw [LinearEquiv.symm_apply_apply] at hh
  rw [map_smul,← Rat.cast_smul_eq_qsmul ℝ,← hh]
  exact cycleMap_value F i p hP hRank z

include R hc hp hb in
/-- No map from integral cycles into arithmetic K-theory is supplied.
The uniqueness refers to the fixed double-prime normalization of r. -/
theorem both_from_place_comparison :
    (∀ η : ℝ, 0 < η → DepthAtAllWeights F η) ∧
    ∀ i, ∃! ψ : BBDR.Quot F i →+ E (i+2),
      BBDR.RegulatorFormula F i (r i) ψ ∧ ∀ η : ℝ, 0 < η → BBDR.LocalizedRank F i ψ η := by
  constructor
  · intro η hη
    exact universal_depth F η hη (fun i =>
      global_local_test F i η ((global_iff F i).mpr ⟨_,global_evaluation F E R a H hc i⟩))
      (fun i => rank_from_citations F i (comparison F E R (borelRank_of_volume F E r hb) i))
  have ht := periods_in_image F E R a H r hc hp hb
  exact fun i => BBDR.zagier_from_containment F i (r i) (hb i)
    (fun j _ => ⟨E (j+2),inferInstance,inferInstance,r j,hb j,ht j⟩) (ht i)

end GoncharovCut.Presentation.Spec.EdgeRealization
open GoncharovCut.Presentation.Spec.EdgeRealization
#print axioms global_evaluation
#print axioms normalized_edge_at
#print axioms normalized_edge
#print axioms periods_in_image
#print axioms both_from_place_comparison
