import SourcePeriod
import SourceDepth
import SourceZagier

/-!
# Source-level number-field implications

The two arithmetic formulas use the same integral regulator. The
depth proof uses only the rank part of that input. Its other inputs
concern words, the full arithmetic kernel and the real period over
the complex numbers. It does not require a comparison between a
Borel class and a Hodge class on the edge.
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

open NumberFieldReview
variable (F : Type) [Field F] [NumberField F]

def ClassicalSpan : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∀ x : (formal F).weights n,
    x.val ∈ Submodule.span ℚ (Set.range (fun a : Fˣ => -projectedIntegral F (1 :: List.replicate (n-1) 0) a.val)) ↔
      (formal F).d x.val = 0

def DepthCriterion : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∀ k : ℕ, ∀ x : (formal F).weights n,
    x.val ∈ integralDepth F n k ↔
      (formal F).lieCut (degree (n-2)) n k (independent F) (anti F) (jacobi F) x = 0

def Graded : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∀ k : ℕ,
    ∃! e : (formal F).gr n k ≃ₗ[ℚ]
        Shuffle.model (degree (n-2)) n (k+1) (formal F).firstLayer,
      ∀ x : (formal F).D n (k+1),
        Shuffle.evaluate (degree (n-2)) n (k+1) (formal F).firstLayer (Nat.succ_pos k)
          (e (Submodule.Quotient.mk x)) =
        Shuffle.evaluate (degree (n-2)) n (k+1) (formal F).weights (Nat.succ_pos k)
          ((formal F).lieCut (degree (n-2)) n k (independent F) (anti F) (jacobi F) x.val)

theorem cmrr {η : ℝ} (h : DepthAtAllWeights F η) :
    ClassicalSpan F ∧ DepthCriterion F ∧ Graded F := by
  exact ⟨cmrr42_integrals F h,cmrr44_integrals F h,cmrr44_graded F h⟩

variable (A : ℕ → Type) [∀ n, AddCommGroup (A n)] (r : ∀ j, A (j+2) →+ target F j)

def Zagier : Prop :=
  ∀ j, ∃! g : NativeQuot F standard j →+ (ℚ ⊗[ℤ] A (j+2)),
    Diagram F standard j (rationalRegulator F j (r j)) g ∧
    g.range.FG ∧ Function.Injective g ∧
    Module.finrank ℚ (ℚ ⊗[ℤ] ↥g.range) = count F j ∧
    ∀ η : ℝ, 0 < η → Result F standard j g η

def Generation : Prop :=
  ∀ η : ℝ, 0 < η → ∀ i : ℕ, Submodule.span ℚ (Set.range ((formal F).symbols i (η:=η))) = ⊤

variable (B : Arithmetic F) (P : ComplexData F B)
    (hk : Arithmetic.Identification F B (fun n => ℚ ⊗[ℤ] A n))

/- No Borel covolume or cycle map is used for the depth conclusion. -/
include P hk in
theorem goncharov (h : EdgeRealization.BorelRank F (fun n => ℚ ⊗[ℤ] A n)) :
    Generation F ∧ ClassicalSpan F ∧ DepthCriterion F ∧ Graded F :=
  ⟨fun η hη => (NumberFieldAudit.depth F B P _ hk h η hη).1,cmrr F (NumberFieldAudit.depth F B P _ hk h 1 one_pos)⟩

/- The rank and volume formula is supplied in Beilinson's coordinates,
as in BBDR (2.3)-(2.4). The arithmetic comparison in the depth proof
uses the same rationalization, with the rank already available. -/
include P hk in
theorem both
    (hb : ∀ j, IntegralBorel F j (r j))
    (hc : ∀ j, ComparisonExists F standard j (rationalRegulator F j (r j))) :
    Zagier F A r ∧ Generation F ∧ ClassicalSpan F ∧ DepthCriterion F ∧ Graded F := by
  have h := shared_rank F (fun n => ℚ ⊗[ℤ] A n)
    (fun j => rationalRegulator F j (r j)) (fun j => integral_borel F j (r j) (hb j))
  exact ⟨source_zagier F A r hb hc,goncharov F A B P hk h⟩

end NumberFieldAudit
#print axioms NumberFieldAudit.cmrr
#print axioms NumberFieldAudit.goncharov
#print axioms NumberFieldAudit.both
