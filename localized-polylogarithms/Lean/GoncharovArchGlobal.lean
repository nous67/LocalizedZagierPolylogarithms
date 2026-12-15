import GoncharovArchDomain
import GoncharovPositiveFinal
import GoncharovSignFinal
import GoncharovSymmetryFormal

/-!
# From archimedean vanishing to localized generation in weight two

Complex places exclude only zero and one for embedded field elements.
The real places impose a simultaneous unit interval, from which the
five-term identities extend vanishing to the whole field. Apply this
extension to the quotient by the image of the local span.
-/
noncomputable section
open scoped Classical
open NumberField GoncharovDilogr
namespace GoncharovArch

theorem global_zero (F : Type) [Field F] [NumberField F]
    {V : Type} [AddCommGroup V] [Module ℚ V] {f : F → V}
    (h : FiveRelation f) (h₀ : f 0 = 0) (h₁ : f 1 = 0)
    (hz : ∀ x, emb F x ∈ Ω F → f x = 0) (x : F) : f x = 0 := by
  let I := {σ : InfinitePlace F // σ.IsReal}
  let ρ : I → F →+* ℝ := fun σ => InfinitePlace.embedding_of_isReal σ.property
  have hu (a : F) (ha : ∀ i, 0 < ρ i a ∧ ρ i a < 1) : f a = 0 := by
    by_cases he : a = 0
    · exact he.symm ▸ h₀
    by_cases he' : a = 1
    · exact he'.symm ▸ h₁
    apply hz a
    apply omega_mem F a he he'
    intro σ hσ
    rw [← InfinitePlace.embedding_of_isReal_apply hσ,Complex.ofReal_re]
    exact ha ⟨σ,hσ⟩
  by_cases hI : Nonempty I
  · apply h.zero_of_positive ρ h₀ h₁ _ x
    intro a ha
    by_cases he : a = 1
    · exact he.symm ▸ h₁
    exact h.positive ρ hu a ha he
  · exact hu x fun i => (hI ⟨i⟩).elim

end GoncharovArch

open Goncharov PeriodCriterion GoncharovArch
namespace GoncharovCut.Presentation.Spec
set_option maxHeartbeats 3600000
set_option synthInstance.maxHeartbeats 360000
set_option synthInstance.maxSize 820
set_option maxRecDepth 3700

theorem weight_two_claim_of_arch (F : Type) [Field F] [NumberField F]
    (η : ℝ) (_hη : 0 < η)
    (h : ∀ (V : Type) [AddCommGroup V] [Module ℚ V] (f : F → V),
      FiveRelation f → f 0 = 0 → f 1 = 0 →
      (∀ x, region F η x → f x = 0) → ∀ x, emb F x ∈ Ω F → f x = 0) :
    Claim F 0 η := by
  let S := Submodule.span ℚ (Set.range ((formal F).symbols 0 (η:=η)))
  let P : (formal F).Letters 0 →ₗ[ℚ] Space (W F) :=
    ((formal F).K (degree 0 0)).subtype.comp (LinearMap.proj 0)
  let U := S.map P
  let f : F → Space (W F) ⧸ U := fun x => U.mkQ ((formal F).poly 2 x)
  have hf : FiveRelation f := by
    intro x y hx hx' hy hy' hxy
    simpa only [f,map_add,map_sub,map_zero] using congrArg U.mkQ (five_term x y hx hx' hy hy' hxy)
  have hf₀ : f 0 = 0 := by unfold f; rw [formal_poly_zero,map_zero]
  have hf₁ : f 1 = 0 := by unfold f; rw [formal_poly_one,map_zero]
  have hz (x : F) (hx : region F η x) : f x = 0 := by
    let a : Points F η := ⟨x,hx⟩
    unfold f
    rw [Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
    exact ⟨(formal F).symbols 0 a,Submodule.subset_span (Set.mem_range_self a),rfl⟩
  have hall := global_zero F hf hf₀ hf₁ (h _ f hf hf₀ hf₁ hz)
  have hS : S = ⊤ := by
    apply top_unique
    rw [← weight_two_diagonal F]
    apply Submodule.span_le.mpr
    rintro _ ⟨x,rfl⟩
    have he := hall (x:F)
    change U.mkQ ((formal F).poly 2 (x:F)) = 0 at he
    rw [Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero] at he
    obtain ⟨y,hy,he⟩ := he
    have he' : y = (formal F).diagonal (degree 0) (lower 0) id x := by
      funext j
      obtain rfl : j = 0 := by omega
      exact Subtype.ext he
    exact he' ▸ hy
  exact ⟨hS,(formal F).depthResult_of_generation 0 (asUnit (F:=F) (η:=η)) hS
    (independent F) (anti F) (jacobi F)⟩

end GoncharovCut.Presentation.Spec
#print axioms GoncharovArch.global_zero
#print axioms GoncharovCut.Presentation.Spec.weight_two_claim_of_arch
