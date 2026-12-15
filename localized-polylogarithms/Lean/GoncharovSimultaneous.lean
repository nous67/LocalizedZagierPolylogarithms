import GoncharovCommon

/-!
# Simultaneous generation reduced to the coordinate and cut identities

The equality of real spans has no common-law hypothesis. It works even
when the rows generate a proper subspace or the ambient space is infinite
dimensional. The rational and depth statements still have explicit inputs.
-/
noncomputable section
open NumberField PeriodCriterion GoncharovSample DepthLift DirectSymbol
open scoped Classical TensorProduct
namespace Goncharov
set_option maxHeartbeats 6700000
set_option synthInstance.maxHeartbeats 440000
set_option maxRecDepth 4100

variable (F : Type) [Field F] [NumberField F] (i : ℕ) {η : ℝ} (hη : 0 < η)
    {V : Type*} [AddCommGroup V] [Module ℝ V]
    (H : Rows (i+2) (PeriodCriterion.Index F i) (RealLog F × RealLog F) V)
    (haff : ∀ j r, AffineFirst (H j r)) (hg : Generates F i H)

include haff hη
theorem simultaneous_real :
    Submodule.span ℝ (Set.range (fun x : Points F η => column F i (canonical F) H x.val)) =
    Submodule.span ℝ {v | ∃ j r x, H j r (fun _ => x) = v} := by
  let W := Submodule.span ℝ {v | ∃ j r x, H j r (fun _ => x) = v}
  have h (x : RealLog F × RealLog F) (j : PeriodCriterion.Index F i) :
      eval H j x ∈ W :=
    W.sum_mem fun r _ => Submodule.subset_span ⟨j,r,x,rfl⟩
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨x,rfl⟩
    exact W.sum_mem fun j _ => W.smul_mem _ (h _ j)
  · apply Submodule.span_le.mpr
    rintro _ ⟨j,r,x,rfl⟩
    exact number_field_blocks F i hη H haff (common F i hη)
      (Submodule.span ℝ (Set.range (fun a : Points F η => column F i (canonical F) H a.val)))
      (fun y hy => Submodule.subset_span ⟨(⟨y,hy⟩ : Points F η),rfl⟩) j r x

include hg
theorem symbols_span {M : Type*} [AddCommGroup M] [Module ℚ M]
    (u : Points F η → M) (A : (ℝ ⊗[ℚ] M) →ₗ[ℝ] V) (hA : Function.Injective A)
    (ha : ∀ x, A ((1:ℝ) ⊗ₜ[ℚ] u x) = column F i (canonical F) H x.val) :
    Submodule.span ℚ (Set.range u) = ⊤ := by
  exact number_field_simultaneous F i hη H haff (common F i hη) hg u A hA ha

variable {I : Type*} [Fintype I] [DecidableEq I]
    {K : I → Type*} [∀ a, AddCommGroup (K a)] [∀ a, Module ℚ (K a)]
    {X : Type*} [AddCommGroup X] [Module ℚ X]
    {T : ℕ → Type*} [∀ j, AddCommGroup (T j)] [∀ j, Module ℚ (T j)]

theorem depth_of_coordinates_and_cuts (wt : I → ℕ) (n : ℕ)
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
  exact number_field_depth F i hη H haff (common F i hη) hg wt n u A hA ha
    P hmono cut hzero B lift hupper hwords hmem hcut k

end Goncharov
#print axioms Goncharov.simultaneous_real
#print axioms Goncharov.symbols_span
#print axioms Goncharov.depth_of_coordinates_and_cuts
