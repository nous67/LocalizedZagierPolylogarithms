import GoncharovEdgeComparisonRegulator
import GoncharovPrimitiveQuot

/-!
# Exact map on the integral quotient and the rational isomorphism

The arithmetic edge and the formal image of every integral cycle
uniquely determine the isomorphism after tensoring with ℚ. It exists
before one invokes the Borel volume formula or regulator comparison.

At a specified comparison factor u the normalized additive regulator
map differs from that isomorphism on integral arguments by the explicit
nonzero rational (n−1)! u / leadFactor n. This calculation retains the
factorial, phase and power of two in the conventions of the two formulas.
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
    (R : EdgeRealization F E) (i : ℕ)

/-- This condition involves neither a period functional nor a basis. -/
def RealizesCycles (e : (ℚ ⊗[ℤ] BBDR.Quot F i) ≃ₗ[ℚ] E (i+2)) : Prop :=
  ∀ z : BBDR.Cycle F i, R.ρ (R.edge (i+2) (e ((1:ℚ) ⊗ₜ[ℤ] BBDR.mk F i z))) =
    ((toFormal F i z.val).val,0)

theorem realizesCycles_unique (e f : (ℚ ⊗[ℤ] BBDR.Quot F i) ≃ₗ[ℚ] E (i+2))
    (he : RealizesCycles F E R i e) (hf : RealizesCycles F E R i f) : e = f := by
  apply LinearEquiv.ext
  intro x
  obtain ⟨n,a,hn,hx⟩ := ZagierLocalization.clear x
  obtain ⟨z,rfl⟩ := BBDR.mk_surjective F i a
  apply sub_eq_zero.mp
  apply (ZagierLocalization.zsmul_zero hn _).mp
  rw [smul_sub,← map_zsmul,← map_zsmul,hx]
  exact sub_eq_zero.mpr ((R.exactEdge _ (by omega)).1
    (R.ρ.injective ((he z).trans (hf z).symm)))

variable (p : Periods F) (hg : GlobalValues F i p) (h : BorelRank F E)

def edgeQuotEquiv : (ℚ ⊗[ℤ] BBDR.Quot F i) ≃ₗ[ℚ] E (i+2) :=
  (primitiveQuotEquiv F i p hg (rank_from_citations F i (comparison F E R h i))).trans
    (equivalence F E R i)

theorem edgeQuotEquiv_mk (z : BBDR.Cycle F i) :
    edgeQuotEquiv F E R i p hg h ((1:ℚ) ⊗ₜ[ℤ] BBDR.mk F i z) =
    equivalence F E R i (cycleMap F i p hg
      (rank_from_citations F i (comparison F E R h i)) z) := by
  rw [edgeQuotEquiv,LinearEquiv.trans_apply,primitiveQuotEquiv_mk]

theorem realizes_cycles : RealizesCycles F E R i (edgeQuotEquiv F E R i p hg h) := by
  intro z
  rw [edgeQuotEquiv_mk,← inverse_realizes_edge,LinearEquiv.symm_apply_apply]
  rfl

include hg h in
theorem unique_cycle_equiv :
    ∃! e : (ℚ ⊗[ℤ] BBDR.Quot F i) ≃ₗ[ℚ] E (i+2), RealizesCycles F E R i e :=
  ⟨_,realizes_cycles F E R i p hg h,fun _ he =>
    realizesCycles_unique F E R i _ _ he (realizes_cycles F E R i p hg h)⟩

def mapFactor (i : ℕ) (u : ℚ) : ℚ :=
  ((i+1).factorial:ℚ) * (u / leadFactor (i+2))

theorem mapFactor_ne_zero (u : ℚ) (hu : u ≠ 0) : mapFactor i u ≠ 0 :=
  mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_pos _).ne')
    (div_ne_zero hu (leadFactor_ne_zero (by omega)))

variable (a : ℕ → ℝ) (H : ∀ j, Place F (j+2) → R.C →ₗ[ℚ] ℝ)
    (r : ∀ j, E (j+2) →ₗ[ℚ] Reg F j)
    (hc : ClosedEvaluation F E R a H) (hb : ∀ j, BBDR.BorelLaw F j (r j))

include hc hb in
/-- The formula holds for any isomorphism realizing the cycles and any
additive map with the required regulator identity. -/
theorem comparison_on_quotient (u : ℚ) (hu : ScalarComparison F E R a H r i u)
    (e : (ℚ ⊗[ℤ] BBDR.Quot F i) ≃ₗ[ℚ] E (i+2)) (he : RealizesCycles F E R i e)
    (ψ : BBDR.Quot F i →+ E (i+2)) (hψ : BBDR.RegulatorFormula F i (r i) ψ)
    (z : BBDR.Quot F i) :
    ψ z = mapFactor i u • e ((1:ℚ) ⊗ₜ[ℤ] z) := by
  have hg := global_evaluation F E R a H hc i
  have h := borelRank_of_volume F E r hb
  let b := rank_from_citations F i (comparison F E R h i)
  obtain ⟨w,rfl⟩ := BBDR.mk_surjective F i z
  let x := cycleMap F i (rescale F a (rawCoordinates F E R H)) hg b w
  have hx := normalized_edge_at F E R a H r hc i u hu (equivalence F E R i x)
  rw [LinearEquiv.symm_apply_apply] at hx
  rw [realizesCycles_unique F E R i e _ he (realizes_cycles F E R i _ hg h),
    edgeQuotEquiv_mk,mapFactor,mul_smul,Nat.cast_smul_eq_nsmul]
  apply BBDR.borel_injective F i (r i) (hb i)
  rw [hψ,map_nsmul,map_smul,← Rat.cast_smul_eq_qsmul ℝ,Nat.cast_smul_eq_nsmul]
  exact congrArg ((i+1).factorial • ·)
    ((cycleMap_value F i _ hg b w).symm.trans hx)

include hc hb in
theorem exact_comparison (hp : BorelProportional F E R a H r) :
    ∃ (e : (ℚ ⊗[ℤ] BBDR.Quot F i) ≃ₗ[ℚ] E (i+2)) (ψ : BBDR.Quot F i →+ E (i+2)),
      RealizesCycles F E R i e ∧ BBDR.RegulatorFormula F i (r i) ψ ∧
      (∀ η : ℝ, 0 < η → BBDR.LocalizedRank F i ψ η) ∧
      ∀ u : ℚ, ScalarComparison F E R a H r i u → mapFactor i u ≠ 0 ∧
        ∀ z : BBDR.Quot F i, ψ z = mapFactor i u • e ((1:ℚ) ⊗ₜ[ℤ] z) := by
  obtain ⟨e,he,_⟩ := unique_cycle_equiv F E R i _ (global_evaluation F E R a H hc i)
    (borelRank_of_volume F E r hb)
  obtain ⟨ψ,⟨hψ,hl⟩,_⟩ := (both_from_place_comparison F E R a H r hc hp hb).2 i
  exact ⟨e,ψ,he,hψ,hl,fun u hu => ⟨mapFactor_ne_zero i u hu.1,
    comparison_on_quotient F E R i a H r hc hb u hu e he ψ hψ⟩⟩

end GoncharovCut.Presentation.Spec.EdgeRealization
open GoncharovCut.Presentation.Spec.EdgeRealization
#print axioms realizesCycles_unique
#print axioms edgeQuotEquiv_mk
#print axioms realizes_cycles
#print axioms unique_cycle_equiv
#print axioms mapFactor_ne_zero
#print axioms comparison_on_quotient
#print axioms exact_comparison
