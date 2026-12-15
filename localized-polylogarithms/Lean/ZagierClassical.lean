import ZagierGeneration
import ZagierLocalizationReference

/-!
# Comparison formulated solely on ordinary formal cycles

To use this theorem supply a rational target with reference basis and a
comparison for finite integral sums of boundary zero. No assumption on
the image of the comparison map is included. The displayed determinant
uses the convergent series directly, including its Bernoulli corrections.
-/
noncomputable section
open NumberField Module PeriodCriterion
open scoped Classical TensorProduct
namespace ZagierIntegral
open ZagierComparison ZagierReference
set_option maxHeartbeats 6800000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 4100
variable (F : Type) [Field F] [NumberField F] (v : Values F) (i : ℕ) {η : ℝ} (hη : 0 < η)

structure Comparison where
  K : Type
  [addK : AddCommGroup K]
  [modK : Module ℚ K]
  k : Basis (Place F (i+2)) ℚ K
  r : (ℝ ⊗[ℚ] K) ≃ₗ[ℝ] Reg F i
  ψ : ↥(Cycles F v i) →+ K
  reg : ∀ z : Cycles F v i,
    r ((1:ℝ) ⊗ₜ[ℚ] ψ z) = ((i+1).factorial : ℝ) • sumPeriods F v i z.val

attribute [instance] Comparison.addK Comparison.modK

def Comparison.ref (R : Comparison F v i) : Reference F v i where
  K := R.K
  k := R.k
  r := R.r
  lift := (descend F v i R.r R.ψ R.reg).choose
  compatibility := (descend F v i R.r R.ψ R.reg).choose_spec.2.2

omit [NumberField F] in
theorem Comparison.ref_lift (R : Comparison F v i) (z : FormalZ F) (h : sumBoundary F v i z = 0) :
    (R.ref F v i).lift (liftCycle F v i z h) = R.ψ ⟨z,h⟩ :=
  (descend F v i R.r R.ψ R.reg).choose_spec.2.1 ⟨z,h⟩

def Comparison.covolume (R : Comparison F v i) : Prop :=
  ∃ a : ℚ, a ≠ 0 ∧ (NumberField.dedekindZeta F (↑(i+2:ℕ))).re =
    (a:ℝ) * scale F (i+2) * (basis F i).det (fun j => R.r ((1:ℝ) ⊗ₜ[ℚ] R.k j))

def classicalColumn (w : FormalZ F) : Reg F i :=
  ∑ a ∈ w.support, w a • periods F (i+2) a.val

omit [NumberField F] in
theorem classical_eq (hv : Agrees F v i η) (w : FormalZ F)
    (hw : ∀ a ∈ w.support, region F η a.val) :
    sumPeriods F v i w = classicalColumn F i w := by
  simp only [sumPeriods,LinearMap.toAddMonoidHom_coe,Finsupp.linearCombination_apply,
    Finsupp.sum,classicalColumn]
  exact Finset.sum_congr rfl fun a ha => by rw [hv i le_rfl _ (hw a ha)]

def ClassicalConclusion (η : ℝ) (R : Comparison F v i) : Prop :=
  ∃ (w : Place F (i+2) → FormalZ F) (h : ∀ j, sumBoundary F v i (w j) = 0),
      (∀ j x, x ∈ (w j).support → region F η x.val) ∧
      (∃ B : Basis (Place F (i+2)) ℚ R.K, ∀ j, B j = R.ψ ⟨w j,h j⟩) ∧
      (∀ y : (δ F v i).ker, ∃ n : ℤ, 0 < n ∧ ∃! c : Place F (i+2) → ℤ,
        n • y = ∑ j, c j • liftCycle F v i (w j) (h j)) ∧
      (basis F i).det (fun j => classicalColumn F i (w j)) ≠ 0 ∧
      ∃ q : ℚ, q ≠ 0 ∧ NumberField.dedekindZeta F (↑(i+2:ℕ)) =
        (((q:ℝ) * scale F (i+2) * (basis F i).det
          (fun j => classicalColumn F i (w j)) : ℝ) : ℂ)

theorem comparison_determinant (hind : Independence F i hη) (hv : Agrees F v i η)
    (lower : ∀ j, j < i → Nonempty (Comparison F v j))
    (R : Comparison F v i) (hborel : R.covolume F v i) :
    ClassicalConclusion F v i η R := by
  obtain ⟨w,h,hn,⟨B,hB⟩,hg,hd,hz⟩ := determinant_generation F v i hη hind hv
    (fun j hj => ⟨Comparison.ref F v j (lower j hj).some⟩) (R.ref F v i) hborel
  have heq : (fun j => sumPeriods F v i (w j)) = (fun j => classicalColumn F i (w j)) :=
    funext fun j => classical_eq F v i hv _ (hn j)
  rw [heq] at hd hz
  exact ⟨w,h,hn,⟨B,fun j => (hB j).trans (R.ref_lift F v i _ (h j))⟩,hg,hd,hz⟩

end ZagierIntegral
#print axioms ZagierIntegral.Comparison.ref_lift
#print axioms ZagierIntegral.classical_eq
#print axioms ZagierIntegral.comparison_determinant
