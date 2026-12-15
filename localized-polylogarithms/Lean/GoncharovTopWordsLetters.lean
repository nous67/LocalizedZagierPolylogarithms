import GoncharovQuadFinal

/-!
# Restricting the weights for the longest words

A pattern of length k+1 and total weight at most 2(k+1)+1 can involve
only weights two and three. Projecting the diagonal vectors onto these
two components therefore controls every slot of every such pattern.
-/
noncomputable section
open Finset DepthLift
namespace GoncharovCut.Presentation.Spec
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 380000
set_option maxRecDepth 3400

theorem top_pattern (i k : ℕ) (hk : i+2 ≤ 2*(k+1)+1)
    (m : Fin (k+1) → Fin (i+1)) (hm : m ∈ patterns (degree i) (i+2) (k+1))
    (j : Fin (k+1)) : (m j).val ≤ 1 := by
  have he := (mem_filter.mp hm).2
  simp only [degree,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at he
  have hj : (m j).val ≤ ∑ l, (m l).val :=
    single_le_sum (f := fun l => (m l).val) (fun _ _ => Nat.zero_le _) (mem_univ j)
  omega

variable (F : Type) [Field F] [Infinite F]

theorem top_letters (i k : ℕ) (hi : 1 ≤ i) (hk : i+2 ≤ 2*(k+1)+1)
    (z : (formal F).Letters i) :
    ∃ y ∈ Submodule.span ℚ (Set.range ((formal F).diagonal (degree i) (lower i) id)),
      ∀ m ∈ patterns (degree i) (i+2) (k+1), ∀ j, y (m j) = z (m j) := by
  let e : Fin (1+1) → Fin (i+1) := fun j => ⟨j.val,by omega⟩
  let P : (formal F).Letters i →ₗ[ℚ] (formal F).Letters 1 := LinearMap.pi fun j =>
    LinearMap.proj (R := ℚ) (φ := fun l => ↥((formal F).K (degree i l))) (e j)
  let S := Submodule.span ℚ (Set.range ((formal F).diagonal (degree i) (lower i) id))
  have hs : S.map P = ⊤ := by
    unfold S
    rw [Submodule.map_span,← Set.range_comp]
    exact weight_three_diagonal F
  have hz : P z ∈ S.map P := by rw [hs]; exact Submodule.mem_top
  obtain ⟨y,hy,he⟩ := hz
  refine ⟨y,hy,?_⟩
  intro m hm j
  have hj := top_pattern i k hk m hm j
  let l : Fin (1+1) := ⟨(m j).val,by omega⟩
  have h : y (e l) = z (e l) := congrFun he l
  exact h

end GoncharovCut.Presentation.Spec
#print axioms GoncharovCut.Presentation.Spec.top_pattern
#print axioms GoncharovCut.Presentation.Spec.top_letters
