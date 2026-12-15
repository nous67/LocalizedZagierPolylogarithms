import SourcePrimitive

/-!
# Restricting a complex period via field homomorphisms

KRS II §4.4.1 takes the source arithmetic correlators to the complex
ones. The real period of §7.1 and Lemma 7.4 is then evaluated on the
complex side. Only the ordinary power-series disc away from zero is
used. The chosen real scaling may depend on the weight.
-/
noncomputable section
open scoped Classical TensorProduct
open NumberField PeriodCriterion BBDR.Published
open GoncharovCut GoncharovCut.Presentation GoncharovCut.Presentation.Spec
namespace NumberFieldAudit
set_option maxHeartbeats 4600000
set_option synthInstance.maxHeartbeats 350000
set_option synthInstance.maxSize 950
set_option maxRecDepth 4100

open GoncharovPeriod.KRS EdgeRealization

variable (F : Type) [Field F] [NumberField F] (B : Arithmetic F)

/-- D can be G(ℂ). Its use requires neither an inverse realization
over ℂ nor identification of a complex Hodge target across places. -/
structure ComplexData where
  D : Type
  [add : AddCommGroup D]
  [mod : Module ℚ D]
  c : List ℂ → D
  applyEmbedding : (F →+* ℂ) → B.C →ₗ[ℚ] D
  natural : ∀ (σ : F →+* ℂ) L, 3 ≤ L.length →
    applyEmbedding σ (B.c L) = c (L.map σ)
  realPeriod : ℕ → D →ₗ[ℚ] ℝ
  scalar : ℕ → ℝ
  evaluation : ∀ j : ℕ, 4 ≤ j+2 → scalar (j+2) ≠ 0 ∧
    ∀ z : ℂ, z ≠ 0 → ‖z‖ < 1 →
      (realPeriod (j+2) (-c (classicalWord j z)) : ℂ) = literal (j+2) (scalar (j+2)) z

attribute [instance] ComplexData.add ComplexData.mod

theorem disc_bounds {z : ℂ} (h : ‖z-1/2‖ < 1/4) :
    1/4 < ‖z‖ ∧ ‖z‖ < 3/4 := by
  have he := abs_lt.mp (lt_of_le_of_lt (abs_norm_sub_norm_le z (1/2:ℂ)) h)
  rw [show ‖(1/2:ℂ)‖ = 1/2 by norm_num] at he
  constructor <;> linarith

variable (P : ComplexData F B)
    (E : ℕ → Type) [∀ n, AddCommGroup (E n)] [∀ n, Module ℚ (E n)]
    (hk : Arithmetic.Identification F B E)

def pullback : CorrelatorRealization F E (Arithmetic.model F B E hk) where
  D := P.D
  fieldCor := B.c
  hodgeCor := P.c
  map := P.applyEmbedding
  period := P.realPeriod
  realize L h := B.onWords L (by omega)
  natural := P.natural

theorem window :
    NumberFieldReview.LocalPeriods F E (Arithmetic.model F B E hk) (pullback F B P E hk)
      P.scalar := by
  intro j hn
  obtain ⟨hnz,he⟩ := P.evaluation j hn
  refine ⟨hnz,1/4,by norm_num,fun z hz => ?_⟩
  obtain ⟨hlo,hhi⟩ := disc_bounds (z:=z) (hz.trans_le (min_le_right _ _))
  exact he z (norm_pos_iff.mp (by linarith)) (by linarith)

include hk P in
/-- This depth statement uses only the arithmetic kernel identification
and the rank table, with no assumptions about the cycle regulator. -/
theorem depth (h : BorelRank F E) (η : ℝ) (hη : 0 < η) :
    DepthAtAllWeights F η :=
  shrinking_window F E (Arithmetic.model F B E hk) h P.scalar
    (CorrelatorRealization.functionals F E _ (pullback F B P E hk))
    (NumberFieldReview.compatible_windows F E _ _ _ (window F B P E hk)) η hη

end NumberFieldAudit
#print axioms NumberFieldAudit.disc_bounds
#print axioms NumberFieldAudit.pullback
#print axioms NumberFieldAudit.window
#print axioms NumberFieldAudit.depth
