import GoncharovFormalDepth

/-!
# Unconditional depth in weight two

Every triangle translates to one with middle vertex zero. If either other
vertex vanishes the result is sparse. Otherwise scaling gives a classical
dilogarithm symbol. This generates the entire weight space using all units
of the field and needs no period comparisons or localization.
-/
noncomputable section
open scoped Classical
namespace GoncharovCut.Presentation.Spec
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 360000
set_option synthInstance.maxSize 820
set_option maxRecDepth 3600

section
variable {F V : Type} [Field F] [AddCommGroup V] [Module ℚ V] (B : Coalgebra F V)
  (ht : ∀ a b c : F, B.cor [a-b,0,c-b] = B.cor [a,b,c])

include ht

private theorem triangle (a b c : F) (P : Submodule ℚ V)
    (hp : ∀ x : Fˣ, B.poly 2 x ∈ P) :
    B.cor [a,b,c] ∈ P := by
  rw [← ht a b c]
  by_cases ha : a-b = 0
  · rw [ha]
    by_cases hc : c-b = 0
    · rw [hc]
      have h : B.cor [0,0,0] = 0 :=
        B.sparse (fun _ => 1) [none,none,none] (by decide)
      rw [h]
      exact P.zero_mem
    · have h : B.cor [0,0,c-b] = 0 :=
        B.sparse (fun _ => Units.mk0 (c-b) hc) [none,none,some 0] (by decide)
      rw [h]
      exact P.zero_mem
  by_cases hc : c-b = 0
  · rw [hc]
    have h : B.cor [a-b,0,0] = 0 :=
      B.sparse (fun _ => Units.mk0 (a-b) ha) [some 0,none,none] (by decide)
    rw [h]
    exact P.zero_mem
  let u := Units.mk0 (a-b) ha
  let v := Units.mk0 (c-b) hc
  change B.cor [(u:F),0,(v:F)] ∈ P
  rw [← B.scale u⁻¹ _ (by simp)]
  simp only [List.map_cons,List.map_nil,← Units.val_mul,inv_mul_cancel,Units.val_one,mul_zero]
  exact P.neg_mem_iff.mp (hp (u⁻¹*v))

private theorem weight_two_le (P : Submodule ℚ V)
    (hp : ∀ x : Fˣ, B.poly 2 x ∈ P) :
    B.weights 2 ≤ P := by
  apply Submodule.span_le.mpr
  rintro _ ⟨e,L,hl,rfl⟩
  match L with
  | [a,b,c] => exact triangle B ht (label e a) (label e b) (label e c) P hp
  | [] | [_] | [_,_] | _::_::_::_::_ => simp at hl

private theorem first_aux : B.firstLayer 2 = B.K 2 := by
  refine le_antisymm (B.first_le 2) ?_
  exact le_trans inf_le_left
    (weight_two_le B ht _ (fun x => B.letter_first 2 x le_rfl))

private theorem D_aux : B.D 2 1 = ⊤ := by
  apply top_unique
  intro x _
  have h := weight_two_le B ht (B.firstLayer 2)
    (fun t => B.letter_first 2 t le_rfl) x.property
  obtain ⟨y,hy,he⟩ := h
  exact (show y = x from Subtype.ext he) ▸ hy

private theorem diag_aux :
    Submodule.span ℚ (Set.range (B.diagonal (degree 0) (lower 0) id)) = ⊤ := by
  let S := Submodule.span ℚ (Set.range (B.diagonal (degree 0) (lower 0) id))
  let f : (∀ j : Fin (0+1), ↥(B.K (degree 0 j))) →ₗ[ℚ] V :=
    (B.K (degree 0 0)).subtype.comp (LinearMap.proj 0)
  have hm : B.weights 2 ≤ S.map f := by
    apply weight_two_le B ht
    intro x
    exact ⟨_,Submodule.subset_span (Set.mem_range_self x),rfl⟩
  apply top_unique
  intro x _
  obtain ⟨y,hy,he⟩ := hm (show f x ∈ B.weights 2 from (x 0).property.1)
  have h : y = x := by
    funext j
    obtain rfl : j = 0 := by omega
    exact Subtype.ext he
  exact h ▸ hy

end

variable (F : Type) [Field F] [Infinite F]

private theorem triangle_translate (a b c : F) :
    (formal F).cor [a-b,0,c-b] = (formal F).cor [a,b,c] := by
  change cor (W F) [a-b,0,c-b] = cor (W F) [a,b,c]
  simpa only [List.map_cons,List.map_nil,sub_eq_add_neg,add_neg_cancel] using
    translate (W F) (Arel_le_W F) (-b) [a,b,c]

theorem weight_two_first : (formal F).firstLayer 2 = (formal F).K 2 :=
  first_aux (formal F) (triangle_translate F)

theorem weight_two_D : (formal F).D 2 1 = ⊤ :=
  D_aux (formal F) (triangle_translate F)

theorem weight_two_diagonal :
    Submodule.span ℚ (Set.range ((formal F).diagonal (degree 0) (lower 0) id)) = ⊤ :=
  diag_aux (formal F) (triangle_translate F)

theorem weight_two_depth :
    (formal F).depthResult 0 id (independent F) (anti F) (jacobi F) :=
  (formal F).depthResult_of_generation 0 id (weight_two_diagonal F)
    (independent F) (anti F) (jacobi F)

theorem weight_two_lie (k : ℕ) :
    (formal F).lieConclusion (degree 0) 2 k (independent F) (anti F) (jacobi F) :=
  ((weight_two_depth F 0).2.2 k).2.1

end GoncharovCut.Presentation.Spec
open GoncharovCut.Presentation.Spec
#print axioms weight_two_first
#print axioms weight_two_D
#print axioms weight_two_diagonal
#print axioms weight_two_depth
#print axioms weight_two_lie
