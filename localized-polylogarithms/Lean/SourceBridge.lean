import SourceAssembly
import SourceTargets
import SourcePlaces
import SourceCutRepeated

/-!
# Number-field conclusions with the individual source statements exposed

The formal target of the external realization is the direct sum of the
exact-weight quotients together with the weight-one logarithm presentation.
Its conversion to the space used for localized generation is internal.

Interpret A n as K_{2n−1}(F), C and D as the arithmetic correlator
spaces over F and ℂ, and δ as the full cobracket written in tensors.
The premises below remain mathematical inputs. None of the three
spaces or their comparison maps is asserted here to exist.
-/

noncomputable section
open scoped Classical TensorProduct
open NumberField PeriodCriterion BBDR.Published
open GoncharovCut GoncharovCut.Presentation GoncharovCut.Presentation.Spec
open GoncharovPeriod.KRS EdgeRealization
namespace NumberFieldAudit

set_option maxHeartbeats 5900000
set_option synthInstance.maxHeartbeats 350000
set_option synthInstance.maxSize 950
set_option maxRecDepth 4700

variable (F : Type) [Field F] [NumberField F]
    (A : ℕ → Type) [∀ n, AddCommGroup (A n)] (r : ∀ j, A (j+2) →+ target F j)
    (C : Type) [AddCommGroup C] [Module ℚ C] (c : List F → C)
    (δ : C →ₗ[ℚ] C ⊗[ℚ] C) (s : ℚ)
    (ρ : C →ₗ[ℚ] SourceAffine.Native F)
    (D : Type) [AddCommGroup D] [Module ℚ D] (d : List ℂ → D)
    (σmap : (F →+* ℂ) → C →ₗ[ℚ] D)
    (p : ℕ → D →ₗ[ℚ] ℝ) (a : ℕ → ℝ)

/-- The named inputs are ordered by their mathematical roles.
The K-group identification concerns the full kernel before projecting
out weight one. The cut formula is required on distinct words only. -/
theorem aligned
    (hb : ∀ j, IntegralBorel F j (r j))
    (hc : ∀ j, ComparisonExists F standard j (rationalRegulator F j (r j)))
    (hspan : Submodule.span ℚ {x : C | ∃ L : List F, 2 ≤ L.length ∧ L.Nodup ∧ c L = x} = ⊤)
    (hs : s ≠ 0)
    (hcut : ∀ L : List F, 2 ≤ L.length → L.Nodup → δ (c L) = SourceCut.normalized s c L)
    (hword : ∀ L : List F, 2 ≤ L.length → ρ (c L) = SourceAffine.word F L)
    (hinj : Function.Injective ρ)
    (hk : ∀ n : ℕ, 2 ≤ n → Nonempty ((ℚ ⊗[ℤ] A n) ≃ₗ[ℚ]
      ↥(weight F c n ⊓ LinearMap.ker δ : Submodule ℚ C)))
    (hσ : ∀ (σ : F →+* ℂ) (L : List F), 3 ≤ L.length → σmap σ (c L) = d (L.map σ))
    (hp : ∀ j : ℕ, 4 ≤ j+2 → a (j+2) ≠ 0 ∧ ∀ z : ℂ, z ≠ 0 → ‖z‖ < 1 →
      (p (j+2) (-d (classicalWord j z)) : ℂ) = literal (j+2) (a (j+2)) z) :
    Zagier F A r ∧ Generation F ∧ ClassicalSpan F ∧ DepthCriterion F ∧ Graded F := by
  let B : Arithmetic F := {
    C := C
    c := c
    δ := δ
    s := s
    hs := hs
    span := hspan
    onDistinct := hcut
    r := (SourceAffine.toFull F).toLinearMap.comp ρ
    onWords := by
      intro L h
      rw [LinearMap.comp_apply,hword L h,LinearEquiv.coe_coe]
      exact SourceAffine.toFull_word F L
    injective := (SourceAffine.toFull F).injective.comp hinj }
  let P : ComplexData F B := {
    D := D
    c := d
    applyEmbedding := σmap
    natural := hσ
    realPeriod := p
    scalar := a
    evaluation := hp }
  exact both F A r B P hk hb hc

end NumberFieldAudit
#print axioms NumberFieldAudit.aligned
