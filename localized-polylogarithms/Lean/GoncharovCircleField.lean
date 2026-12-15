import GoncharovCircleHodge
import NumberFieldStatements

/-!
# Pulling back the Hodge values via the number field alone

An alternate route to the local result. Use the inverse of the formal
realization only over F. For each embedding, the map from the graded
object of F to an ambient complex Hodge target need only send
correlators to the indicated correlators. The period calculation is
used on classical arguments within one quarter of the midpoint.

The hypotheses are the graded comparison, existence of the realization
maps and the Hodge formula. No isomorphism over ℂ, descent of a period
on the complex formal quotient, boundary values on the unit circle or
continuity hypotheses are needed.
-/
noncomputable section
open scoped Classical TensorProduct
open Goncharov GoncharovPeriod GoncharovPeriod.KRS ZagierIntegral
namespace GoncharovCut.Presentation.Spec
set_option maxHeartbeats 5500000
set_option synthInstance.maxHeartbeats 480000
set_option synthInstance.maxSize 930
set_option maxRecDepth 4400

variable (F : Type) [Field F] [NumberField F] (i : ℕ) (G : GradedComparison F i)

/-- Realization of correlator generators and the scalar evaluation.
In the intended interpretation, the first law is KRS Theorem 7.28
(arXiv:2606.23863v1), and the second is Theorem 7.29(2). One can also
take H to be G(ℂ) using functoriality in the embedding, with period on
H obtained by composing Hodge realization and the real period. -/
structure PlaceRealization where
  H : Type
  [addH : AddCommGroup H]
  [modH : Module ℚ H]
  fieldCor : List F → G.C
  targetCor : List ℂ → H
  map : (F →+* ℂ) → G.C →ₗ[ℚ] H
  period : H →ₗ[ℚ] ℝ
  formalCor : ∀ L, 5 ≤ L.length → L.length ≤ i+3 →
    G.realization (fieldCor L) = Full.fullCor (W F) L
  hodgeCor : ∀ (σ : F →+* ℂ) L, 5 ≤ L.length → L.length ≤ i+3 →
    map σ (fieldCor L) = targetCor (L.map σ)

attribute [instance] PlaceRealization.addH PlaceRealization.modH

variable (D : PlaceRealization F i G) (a : ℕ → ℝ)

def classicalWord {K : Type} [Field K] (j : ℕ) (x : K) : List K :=
  1 :: (List.replicate (j+1) 0 ++ [x])

theorem classicalWord_length {K : Type} [Field K] (j : ℕ) (x : K) :
    (classicalWord j x).length = j+3 := by
  simp only [classicalWord,List.length_cons,List.length_append,
    List.length_replicate,List.length_nil]

omit [NumberField F] in
theorem classicalWord_map (σ : F →+* ℂ) (j : ℕ) (x : F) :
    (classicalWord j x).map σ = classicalWord j (σ x) := by
  simp only [classicalWord,List.map_cons,List.map_append,List.map_replicate,
    List.map_nil,map_zero,map_one]

/-- The period of a classical symbol is the period of the negative
correlator in the Hodge target. -/
def PlaceWindowFormula : Prop :=
  ∀ j, 4 ≤ j+2 → j ≤ i → a (j+2) ≠ 0 ∧ ∀ z : ℂ, ‖z-1/2‖ < 1/4 →
    (D.period (-D.targetCor (classicalWord j z)) : ℂ) = literal (j+2) (a (j+2)) z

/-- The inverse only occurs here and is the number-field realization. -/
def placeFunctional (σ : F →+* ℂ) : Space (W F) →ₗ[ℚ] ℝ :=
  D.period.comp ((D.map σ).comp
    (G.realization.symm.toLinearMap.comp (LinearMap.inl ℚ (Space (W F)) (Full.G F))))

theorem placeFunctional_cor (σ : F →+* ℂ) (L : List F)
    (hL : 5 ≤ L.length) (hL' : L.length ≤ i+3) :
    placeFunctional F i G D σ ((formal F).cor L) = D.period (D.targetCor (L.map σ)) := by
  have he : ((formal F).cor L, (0 : Full.G F)) = G.realization (D.fieldCor L) := by
    rw [D.formalCor L hL hL',Full.fullCor,Full.line_ne L (by omega)]
    rfl
  change D.period (D.map σ (G.realization.symm ((formal F).cor L, 0))) = _
  rw [he,LinearEquiv.symm_apply_apply,D.hodgeCor σ L hL hL']

theorem placeFunctional_poly (σ : F →+* ℂ) (j : ℕ) (x : F)
    (hn : 4 ≤ j+2) (hj : j ≤ i) :
    placeFunctional F i G D σ ((formal F).poly (j+2) x) =
      D.period (-D.targetCor (classicalWord j (σ x))) := by
  change placeFunctional F i G D σ (-((formal F).cor (classicalWord j x))) = _
  have hlen := classicalWord_length j x
  rw [map_neg,placeFunctional_cor F i G D σ (classicalWord j x) (by omega) (by omega),
    classicalWord_map,map_neg]

def placeCoordinates : Periods F := fun j =>
  if 4 ≤ j+2 then
    (lead (j+2) (a (j+2))).re⁻¹ • LinearMap.pi fun σ : PeriodCriterion.Place F (j+2) =>
      (placeFunctional F i G D σ.val.embedding).comp ((formal F).K (j+2)).subtype
  else GoncharovBW.pairCoordinates F j

variable (η : ℝ) (hD : PlaceWindowFormula F i G D a)

include hD

theorem place_values :
    SymbolValues F i η (placeCoordinates F i G D a) := by
  intro j hj x σ
  by_cases hn : 4 ≤ j+2
  · obtain ⟨ha,hp⟩ := hD j hn hj
    rw [placeCoordinates,if_pos hn]
    change (lead (j+2) (a (j+2))).re⁻¹ *
      placeFunctional F i G D σ.val.embedding ((formal F).poly (j+2) x.val) = _
    rw [placeFunctional_poly F i G D _ j _ hn hj]
    apply coordinate (by omega) ha
    rw [hp _ ((x.property σ.val).trans_le (min_le_right η _)),literal_eq (by omega)]
  rw [placeCoordinates,if_neg hn]
  exact global_local F 1 η _ (GoncharovBW.pair_global_values F) j (by omega) x σ

theorem place_relations : FunctionalEquation F i η :=
  (functional_iff_relations F i η).mpr ((relationTest_iff F i η).mpr
    ⟨_,place_values F i G D a η hD⟩)

theorem depth_from_place_realization (hη : 0 < η) : Claim F i η :=
  depth_from_arithmetic F i η hη (place_relations F i G D a η hD)
    (rank_from_citations F i G)

end GoncharovCut.Presentation.Spec
open GoncharovCut.Presentation.Spec
#print axioms classicalWord_length
#print axioms classicalWord_map
#print axioms placeFunctional_cor
#print axioms placeFunctional_poly
#print axioms place_values
#print axioms place_relations
#print axioms depth_from_place_realization
