import GoncharovFormalDepth

/-!
# A criterion in terms of rational relations on the local symbols

Period values are given explicitly. Testing them on every rational relation
is equivalent to extending them to a rational linear map, without any
generation assumption. The extension need only be specified through the
chosen weight bound.
-/
noncomputable section
open scoped Classical TensorProduct
open GoncharovPeriod Goncharov
namespace GoncharovCut.Presentation.Spec
set_option maxHeartbeats 3500000
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 800
set_option maxRecDepth 3200

section Factor
variable {X U V : Type*} [AddCommGroup U] [Module ℚ U] [AddCommGroup V] [Module ℚ V]
    (a : X → U) (b : X → V)

theorem relations_iff_linear :
    LinearMap.ker (Finsupp.linearCombination ℚ a) ≤ LinearMap.ker (Finsupp.linearCombination ℚ b)
    ↔ ∃ p : U →ₗ[ℚ] V, ∀ x, p (a x) = b x := by
  let A := Finsupp.linearCombination ℚ a
  let B := Finsupp.linearCombination ℚ b
  constructor
  · intro h
    let T := ((LinearMap.ker A).liftQ B h).comp A.quotKerEquivRange.symm.toLinearMap
    obtain ⟨p,hp⟩ := LinearMap.exists_extend T
    have eq (c : X →₀ ℚ) : p (A c) = B c := by
      have ht := LinearMap.congr_fun hp (A.quotKerEquivRange ((LinearMap.ker A).mkQ c))
      change p (A c) = (LinearMap.ker A).liftQ B h
        (A.quotKerEquivRange.symm (A.quotKerEquivRange ((LinearMap.ker A).mkQ c))) at ht
      rw [LinearEquiv.symm_apply_apply,Submodule.mkQ_apply,Submodule.liftQ_apply] at ht
      exact ht
    refine ⟨p,fun x => ?_⟩
    simpa only [A,B,Finsupp.linearCombination_single,one_smul] using eq (Finsupp.single x 1)
  · rintro ⟨p,hp⟩ c hc
    change A c = 0 at hc
    change B c = 0
    have ht : p (A c) = B c := by
      simp only [A,B,Finsupp.linearCombination_apply,Finsupp.sum,map_sum,map_smul,hp]
    rw [← ht,hc,map_zero]

end Factor

variable (F : Type) [Field F] [NumberField F] (i : ℕ) (η : ℝ)

def RelationTest : Prop :=
  ∀ j, j ≤ i →
    LinearMap.ker (Finsupp.linearCombination ℚ fun x : Points F η =>
      (formal F).letter (j+2) (by omega) (asUnit x)) ≤
    LinearMap.ker (Finsupp.linearCombination ℚ fun (x : Points F η)
      (σ : PeriodCriterion.Place F (j+2)) => normalized (j+2) (σ.val.embedding x.val))

def SymbolValues (p : Periods F) : Prop :=
  ∀ j, j ≤ i → ∀ (x : Points F η) (σ : PeriodCriterion.Place F (j+2)),
    p j ((formal F).letter (j+2) (by omega) (asUnit x)) σ =
      normalized (j+2) (σ.val.embedding x.val)

theorem relationTest_iff :
    RelationTest F i η ↔ ∃ p : Periods F, SymbolValues F i η p := by
  constructor
  · intro h
    have g (j : ℕ) : ∃ f : ↥((formal F).K (j+2)) →ₗ[ℚ]
        (PeriodCriterion.Place F (j+2) → ℝ), j ≤ i → ∀ (x : Points F η)
        (σ : PeriodCriterion.Place F (j+2)),
        f ((formal F).letter (j+2) (by omega) (asUnit x)) σ =
          normalized (j+2) (σ.val.embedding x.val) := by
      by_cases hj : j ≤ i
      · obtain ⟨f,hf⟩ := (relations_iff_linear _ _).mp (h j hj)
        exact ⟨f,fun _ x => congrFun (hf x)⟩
      · exact ⟨0,fun hj' => (hj hj').elim⟩
    choose p hp using g
    exact ⟨p,hp⟩
  · rintro ⟨p,hp⟩ j hj
    exact (relations_iff_linear _ _).mpr ⟨p j,fun x => funext (hp j hj x)⟩

abbrev primitiveCut (j : ℕ) := (fullCut F).comp ((formal F).K (j+2)).subtype

/-- An upper bound only. Finiteness is stated explicitly because finrank
alone would return zero in infinite dimension. -/
def PrimitiveBound : Prop :=
  ∀ j, j ≤ i → Module.Finite ℚ (LinearMap.ker (primitiveCut F j)) ∧
    Module.finrank ℚ (LinearMap.ker (primitiveCut F j)) ≤ Fintype.card (PeriodCriterion.Place F (j+2))

end GoncharovCut.Presentation.Spec
#print axioms GoncharovCut.Presentation.Spec.relations_iff_linear
#print axioms GoncharovCut.Presentation.Spec.relationTest_iff
