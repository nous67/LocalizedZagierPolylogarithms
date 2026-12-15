import GoncharovCoprimeBasis
import GoncharovDepth

/-!
# Number-field specialization of the simultaneous and depth criteria

For rows affine in the first logarithm the arithmetic determination
hypothesis is a theorem. The remaining analytic input is common positive
laws for each list of powers. The coordinate and cut inputs are explicit.
-/
noncomputable section
open NumberField PeriodCriterion GoncharovSample DepthLift DirectSymbol
open scoped Classical TensorProduct
namespace Goncharov
set_option maxHeartbeats 5600000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 4600

variable (F : Type) [Field F] [NumberField F] (i : ℕ) {η : ℝ} (hη : 0 < η)
    {V : Type*} [AddCommGroup V] [Module ℝ V]
    (H : Rows (i+2) (PeriodCriterion.Index F i) (RealLog F × RealLog F) V)
    (haff : ∀ j r, AffineFirst (H j r))
    (hl : CommonLaws F i hη {d | d.TotallyPositive}) (hg : Generates F i H)

include haff
theorem number_field_determines :
    Determines F i (canonical F) H {d | d.TotallyPositive} :=
  determines_of_affine F i (canonical F) H _ haff (canonical_grids F (i+2))

include hl
theorem number_field_blocks (W : Submodule ℝ V)
    (hcol : ∀ x : F, region F η x → column F i (canonical F) H x ∈ W) :
    ∀ j r x, H j r (fun _ => x) ∈ W := by
  let S := (fun d : MainData.Coeff F => d.offsets (canonical F)) '' {d | d.TotallyPositive}
  refine row_blocks W H S ?_ ?_
  · rintro _ ⟨d,hD,rfl⟩
    obtain ⟨P,hP,hs,hp⟩ := hl d hD
    exact GoncharovArithmetic.grid F i hη P d (canonical F) W H hcol hP hs hp
  · intro j r hr
    exact number_field_determines F i H haff W j r fun d hD => hr _ ⟨d,hD,rfl⟩

include hg
theorem number_field_simultaneous {M : Type*} [AddCommGroup M] [Module ℚ M]
    (u : Points F η → M) (A : (ℝ ⊗[ℚ] M) →ₗ[ℝ] V) (hA : Function.Injective A)
    (ha : ∀ x, A ((1:ℝ) ⊗ₜ[ℚ] u x) = column F i (canonical F) H x.val) :
    Submodule.span ℚ (Set.range u) = ⊤ := by
  exact simultaneous F i hη (canonical F) H _ hl (number_field_determines F i H haff) hg u A hA ha

variable {I : Type*} [Fintype I] [DecidableEq I]
    {K : I → Type*} [∀ a, AddCommGroup (K a)] [∀ a, Module ℚ (K a)]
    {X : Type*} [AddCommGroup X] [Module ℚ X]
    {T : ℕ → Type*} [∀ j, AddCommGroup (T j)] [∀ j, Module ℚ (T j)]

theorem number_field_depth (wt : I → ℕ) (n : ℕ)
    (u : Points F η → ∀ a, K a)
    (A : (ℝ ⊗[ℚ] (∀ a, K a)) →ₗ[ℝ] V) (hA : Function.Injective A)
    (ha : ∀ x, A ((1:ℝ) ⊗ₜ[ℚ] u x) = column F i (canonical F) H x.val)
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
  exact depth F i hη (canonical F) H _ hl (number_field_determines F i H haff) hg wt n u A hA ha
    P hmono cut hzero B lift hupper hwords hmem hcut k

end Goncharov
#print axioms Goncharov.number_field_determines
#print axioms Goncharov.number_field_blocks
#print axioms Goncharov.number_field_simultaneous
#print axioms Goncharov.number_field_depth
