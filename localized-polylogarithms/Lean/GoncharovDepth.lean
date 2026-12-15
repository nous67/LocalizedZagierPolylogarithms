import GoncharovGeneration
import GoncharovRational
import DepthLift

/-!
# An explicit conditional criterion for the depth filtration

The analytic assumptions are separated from the coordinate map and the
coalgebra assumptions. No span of the desired rational symbols is assumed.
The target word space still needs a concrete identification in any application.
-/
noncomputable section
open NumberField PeriodCriterion GoncharovSample DepthLift
open scoped Classical TensorProduct
namespace Goncharov
set_option maxHeartbeats 4800000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 4600

variable (F : Type) [Field F] [NumberField F] (i : ℕ) {η : ℝ} (hη : 0 < η)
    {E V : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup V] [Module ℝ V]
    (ℓ : Additive Fˣ →+ E)
    (H : Rows (i+2) (PeriodCriterion.Index F i) (E × E) V)
    (D : Set (MainData.Coeff F))
    (hl : CommonLaws F i hη D) (hd : Determines F i ℓ H D) (hg : Generates F i H)

abbrev Points (F : Type) [Field F] [NumberField F] (η : ℝ) := {x : F // region F η x}

include hl hd hg

theorem simultaneous {M : Type*} [AddCommGroup M] [Module ℚ M]
    (u : Points F η → M) (A : (ℝ ⊗[ℚ] M) →ₗ[ℝ] V) (hA : Function.Injective A)
    (ha : ∀ x, A ((1:ℝ) ⊗ₜ[ℚ] u x) = column F i ℓ H x.val) :
    Submodule.span ℚ (Set.range u) = ⊤ := by
  apply rational_span A hA u
  simp_rw [ha]
  exact real_span F i hη ℓ H D hl hd hg

variable {I : Type*} [Fintype I] [DecidableEq I]
    {K : I → Type*} [∀ a, AddCommGroup (K a)] [∀ a, Module ℚ (K a)]
    {X : Type*} [AddCommGroup X] [Module ℚ X]
    {T : ℕ → Type*} [∀ j, AddCommGroup (T j)] [∀ j, Module ℚ (T j)]

theorem depth (wt : I → ℕ) (n : ℕ)
    (u : Points F η → ∀ a, K a)
    (A : (ℝ ⊗[ℚ] (∀ a, K a)) →ₗ[ℝ] V) (hA : Function.Injective A)
    (ha : ∀ x, A ((1:ℝ) ⊗ₜ[ℚ] u x) = column F i ℓ H x.val)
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
  have hs := simultaneous F i hη ℓ H D hl hd hg u A hA ha
  have he := depth_eq_kernel wt n u hs P hmono cut hzero B lift hupper hwords hmem hcut k
  exact ⟨he.1,he.2,⟨gradedEquiv _ _ _ _ he⟩⟩

end Goncharov
#print axioms Goncharov.simultaneous
#print axioms Goncharov.depth
