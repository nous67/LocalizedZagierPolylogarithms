import GoncharovTensorSpan
import GoncharovUnipotent

/-!
# The depth criterion with the concrete tensor space

Only the realization on actual letters and structural identities for
the filtration, cuts, and lifts remain as hypotheses here. A locally
nilpotent linear change on the span of the allowed blocks is permitted.
-/
noncomputable section
open NumberField PeriodCriterion DepthLift Goncharov
open scoped Classical TensorProduct
namespace GoncharovTensor
set_option maxHeartbeats 7200000
set_option synthInstance.maxHeartbeats 410000
set_option synthInstance.maxSize 700
set_option maxRecDepth 4000

variable (F : Type) [Field F] [NumberField F] (i : ℕ) {η : ℝ} (hη : 0 < η)
    (R : Module.End ℝ (Target F i))
    (hs : ∀ v ∈ space F i, R v ∈ space F i)
    (hn : ∀ v ∈ space F i, ∃ k : ℕ, (R^k) v = 0)

include hη hs hn
theorem rational_corrected {M : Type*} [AddCommGroup M] [Module ℚ M]
    (u : Points F η → M)
    (A : (ℝ ⊗[ℚ] M) →ₗ[ℝ] Target F i) (hA : Function.Injective A)
    (hh : LinearMap.range A ≤ space F i)
    (ha : ∀ x, A ((1:ℝ) ⊗ₜ[ℚ] u x) = (1+R) (matrixColumn F i x.val)) :
    LinearMap.range A = space F i ∧ Submodule.span ℚ (Set.range u) = ⊤ :=
  corrected_span (space F i) R hs hn u A hA hh _ (simultaneous F i hη) ha

variable {I : Type*} [Fintype I] [DecidableEq I]
    {K : I → Type*} [∀ a, AddCommGroup (K a)] [∀ a, Module ℚ (K a)]
    {X : Type*} [AddCommGroup X] [Module ℚ X]
    {T : ℕ → Type*} [∀ j, AddCommGroup (T j)] [∀ j, Module ℚ (T j)]

theorem depth_criterion (wt : I → ℕ) (n : ℕ)
    (u : Points F η → ∀ a, K a)
    (A : (ℝ ⊗[ℚ] (∀ a, K a)) →ₗ[ℝ] Target F i) (hA : Function.Injective A)
    (hh : LinearMap.range A ≤ space F i)
    (ha : ∀ x, A ((1:ℝ) ⊗ₜ[ℚ] u x) = (1+R) (matrixColumn F i x.val))
    (P : ℕ → Submodule ℚ X) (hmono : Monotone P)
    (cut : ∀ j, X →ₗ[ℚ] T j) (hzero : LinearMap.ker (cut 0) = ⊥)
    (B : ∀ j (m : Fin (j+1) → I), MultilinearMap ℚ (fun a => K (m a)) (T j))
    (lift : ∀ j, (Fin (j+1) → Points F η) → X)
    (hupper : ∀ j, P j ≤ LinearMap.ker (cut j))
    (hwords : ∀ j, Submodule.map (cut j) (LinearMap.ker (cut (j+1))) ≤
        wordSpace wt n (B j))
    (hmem : ∀ j a, lift j a ∈ P (j+1))
    (hcut : ∀ j a, cut j (lift j a) =
      ∑ m ∈ patterns wt n (j+1), B j m (fun b => u (a b) (m b))) (k : ℕ) :
    P k = LinearMap.ker (cut k) ∧
    Submodule.map (cut k) (P (k+1)) = wordSpace wt n (B k) ∧
    Nonempty (((P (k+1)) ⧸ (P k).comap (P (k+1)).subtype) ≃ₗ[ℚ] wordSpace wt n (B k)) := by
  have hgen := (rational_corrected F i hη R hs hn u A hA hh ha).2
  have he := depth_eq_kernel wt n u hgen P hmono cut hzero B lift hupper hwords hmem hcut k
  exact ⟨he.1,he.2,⟨gradedEquiv _ _ _ _ he⟩⟩

end GoncharovTensor
#print axioms GoncharovTensor.rational_corrected
#print axioms GoncharovTensor.depth_criterion
