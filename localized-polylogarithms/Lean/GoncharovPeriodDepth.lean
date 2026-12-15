import GoncharovLieDepth
import GoncharovPeriodTestsRational
import GoncharovPeriodInjective

/-!
# From rational period data to simultaneous generation and depth

On any truncated coalgebra with independent weights, antisymmetry and
Jacobi, the recursive period construction and two local exterior equations
give all the coordinates. The result uses no global injectivity assumption.
-/
noncomputable section
open scoped Classical TensorProduct
open GoncharovCut Goncharov
namespace GoncharovPeriod.RationalData
set_option maxHeartbeats 3400000
set_option synthInstance.maxHeartbeats 390000
set_option synthInstance.maxSize 750
set_option maxRecDepth 3100

variable {F V : Type} [Field F] [NumberField F] [AddCommGroup V] [Module ℚ V]
    {B : Coalgebra F V} (R : RationalData B) (i : ℕ) {η : ℝ}
    (hη : 0 < η) (hp : R.Determinants i) (hs : R.TailWedge) (hw : R.BottomWedge)
    (hf : R.Formulas i η)

include hη hp hs hw hf

theorem simultaneous :
    LinearMap.range (R.real.A i) = GoncharovTensor.space F i ∧
    Submodule.span ℚ (Set.range (B.symbols i (η:=η))) = ⊤ :=
  B.generation i hη (R.real.A i) (R.injective i hp)
    (fun y => (GoncharovTensor.local_iff F i _).mp
      (R.local_tests hs hw i ((1:ℝ) ⊗ₜ[ℚ] y)))
    (R.real.hcol i η (R.evaluates i η hf))

theorem depth (hi : iSupIndep B.weights) (ha : B.Anti) (hj : B.Jacobi) :
    Submodule.span ℚ (Set.range (B.symbols i (η:=η))) = ⊤ ∧
    B.depthResult i (asUnit (F:=F) (η:=η)) hi ha hj := by
  have hg := (R.simultaneous i hη hp hs hw hf).2
  exact ⟨hg,B.depthResult_of_generation i _ hg hi ha hj⟩

end GoncharovPeriod.RationalData
#print axioms GoncharovPeriod.RationalData.simultaneous
#print axioms GoncharovPeriod.RationalData.depth
