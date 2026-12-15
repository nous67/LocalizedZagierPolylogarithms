import GoncharovEdgeComparisonLocal
import GoncharovEdgeComparisonExact

/-!
# Comparison on actual correlator generators

The first two equalities on generators are the inputs from the
realization and its functoriality. The evaluation on the Hodge target
is a separate hypothesis. The negative sign in the classical word and
the map back to the number field are accounted for in the proof.

All weights n ≥ 2 occur here. We keep the same map to the Hodge target
on the classical generators and on the arithmetic edges.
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
    (R : EdgeRealization F E)

/-- Length three is weight two. Degree one is already part of R. -/
structure CorrelatorRealization where
  D : Type
  [addD : AddCommGroup D]
  [modD : Module ℚ D]
  fieldCor : List F → R.C
  hodgeCor : List ℂ → D
  map : (F →+* ℂ) → R.C →ₗ[ℚ] D
  period : ℕ → D →ₗ[ℚ] ℝ
  realize : ∀ L, 3 ≤ L.length → R.ρ (fieldCor L) = Full.fullCor (W F) L
  natural : ∀ (σ : F →+* ℂ) L, 3 ≤ L.length → map σ (fieldCor L) = hodgeCor (L.map σ)

attribute [instance] CorrelatorRealization.addD CorrelatorRealization.modD

namespace CorrelatorRealization

variable (D : CorrelatorRealization F E R)

def functionals (j : ℕ) (σ : Place F (j+2)) : R.C →ₗ[ℚ] ℝ :=
  (D.period (j+2)).comp (D.map σ.val.embedding)

theorem pullback_word (j : ℕ) (σ : Place F (j+2)) (x : F) :
    functionals F E R D j σ (R.ρ.symm ((formal F).poly (j+2) x,0)) =
      D.period (j+2) (-D.hodgeCor (classicalWord j (σ.val.embedding x))) := by
  let L := classicalWord j x
  have hL : 3 ≤ L.length := by unfold L; rw [classicalWord_length]; omega
  have he : ((formal F).poly (j+2) x,(0 : Full.G F)) = R.ρ (-D.fieldCor L) := by
    rw [map_neg,D.realize L hL,Full.fullCor,Full.line_ne L (by omega),Prod.neg_mk,neg_zero]
    rfl
  rw [he,LinearEquiv.symm_apply_apply,functionals,LinearMap.comp_apply,
    map_neg,D.natural _ L hL]
  unfold L
  rw [classicalWord_map]

variable (a : ℕ → ℝ)

def evaluation (j : ℕ) (z : ℂ) : Prop :=
  (D.period (j+2) (-D.hodgeCor (classicalWord j z)) : ℂ) =
    literal (j+2) (a (j+2)) z

def AtMidpoint : Prop :=
  ∀ j, a (j+2) ≠ 0 ∧ ∃ ε : ℝ, 0 < ε ∧ ∀ z : ℂ, ‖z-1/2‖ < min ε (1/4) →
    evaluation F E R D a j z

def OnDisc : Prop :=
  ∀ j, a (j+2) ≠ 0 ∧ ∀ z : ℂ, z ≠ 0 → z ≠ 1 → ‖z‖ ≤ 1 →
    evaluation F E R D a j z

theorem local_pullback (h : AtMidpoint F E R D a) :
    LocalEvaluation F E R a (functionals F E R D) := by
  intro j
  obtain ⟨ha,ε,hε,hv⟩ := h j
  refine ⟨ha,ε,hε,fun x σ => ?_⟩
  rw [pullback_word]
  exact hv _ (x.property σ.val)

theorem closed_pullback (h : OnDisc F E R D a) :
    ClosedEvaluation F E R a (functionals F E R D) := by
  intro j
  refine ⟨(h j).1,fun σ x => ?_⟩
  rw [pullback_word]
  exact (h j).2 _ ((map_ne_zero _).mpr x.val.property.1)
    (fun he => x.val.property.2 (σ.val.embedding.injective (he.trans (map_one _).symm))) x.property

variable (r : ∀ j, E (j+2) →ₗ[ℚ] Reg F j)
    (hp : BorelProportional F E R a (functionals F E R D) r)
    (hb : ∀ j, BBDR.BorelLaw F j (r j))

include hp hb in
theorem from_midpoint (h : AtMidpoint F E R D a) (η : ℝ) (hη : 0 < η) :
    DepthAtAllWeights F η ∧ ∀ i, LocalFormula F E R i η :=
  both_from_local_comparison F E R a _ r (local_pullback F E R D a h) hp hb η hη

include hp hb in
theorem from_disc (h : OnDisc F E R D a) :
    (∀ η : ℝ, 0 < η → DepthAtAllWeights F η) ∧
    ∀ i, ∃! ψ : BBDR.Quot F i →+ E (i+2), BBDR.RegulatorFormula F i (r i) ψ ∧
      ∀ η : ℝ, 0 < η → BBDR.LocalizedRank F i ψ η :=
  both_from_place_comparison F E R a _ r (closed_pullback F E R D a h) hp hb

end CorrelatorRealization
end GoncharovCut.Presentation.Spec.EdgeRealization
open GoncharovCut.Presentation.Spec.EdgeRealization.CorrelatorRealization
#print axioms pullback_word
#print axioms local_pullback
#print axioms closed_pullback
#print axioms from_midpoint
#print axioms from_disc
