import GoncharovSpecFinal

/-!
# Exact weights in the recursive specialization quotient of CMRR §2.3

The relation space in weight n is exactly the intersection of the
cumulative relation space with that weight. It satisfies the recursion
using only the sum of strictly lower exact-weight relations over F(t).
-/
noncomputable section
namespace GoncharovCut.Presentation.SourceAffine
open Spec
set_option maxHeartbeats 3800000
set_option synthInstance.maxHeartbeats 340000
set_option maxRecDepth 3100

variable (F : Type*) [Field F]

def degree : ℕ → Submodule ℚ (A F)
  | 0 => ⊥
  | n+1 => (prim (n+1) (R n (RatFunc F))).map (difference F)

theorem degree_le (m : ℕ) : degree F m ≤ R m F := by
  cases m with
  | zero => rw [degree]; exact bot_le
  | succ n => rw [degree,R]; exact le_sup_right

theorem degree_weight (m : ℕ) : degree F m ≤ (affine F).weights m := by
  cases m with
  | zero => rw [degree]; exact bot_le
  | succ n =>
    rw [degree]
    rintro _ ⟨x,hx,rfl⟩
    exact Submodule.sub_mem _ (sp_weights _ _ hx.1) (sp_weights _ _ hx.1)

theorem degree_one : degree F 1 = ⊥ := by
  apply eq_bot_iff.mpr
  refine (degree_weight F 1).trans (Submodule.span_le.mpr ?_)
  rintro _ ⟨e,L,hL,rfl⟩
  exact low _ le_rfl _ (by rw [readList,List.length_map,hL])

theorem cumulative (m : ℕ) : R m F = ⨆ j ≤ m, degree F j := by
  apply le_antisymm
  · induction m with
    | zero => rw [R]; exact bot_le
    | succ m ih =>
      rw [R]
      refine sup_le (ih.trans ?_) ?_
      · refine iSup_le fun j => iSup_le fun hj => ?_
        exact le_iSup₂_of_le j (Nat.le_succ_of_le hj) le_rfl
      · exact le_iSup₂_of_le (m+1) le_rfl le_rfl
  · exact iSup_le fun j => iSup_le fun hj => (degree_le F j).trans (R_mono F hj)

theorem recursive (n : ℕ) :
    degree F (n+1) =
      (prim (n+1) (⨆ j ≤ n, degree (RatFunc F) j)).map (difference F) := by
  rw [← cumulative,degree]

theorem exact_weight (m : ℕ) :
    allRel F ⊓ (affine F).weights m = degree F m := by
  apply le_antisymm _ (le_inf ((degree_le F m).trans (R_le_all F m)) (degree_weight F m))
  have hp : allRel F ≤ (degree F m).comap (project _ (homogeneous_Arel F) m) := by
    apply allRel_le
    intro n x hx
    have hw : atPoint (0:F) x - atPoint (1:F) x ∈ (affine F).weights (n+1) :=
      Submodule.sub_mem _ (sp_weights _ _ hx.1) (sp_weights _ _ hx.1)
    rw [Submodule.mem_comap]
    by_cases he : n+1 = m
    · subst m
      rw [project_eq_self _ (basic_le_Arel F) (compatible_Arel F) _ _ hw,degree]
      exact ⟨x,hx,rfl⟩
    · rw [project_other F he hw]
      exact Submodule.zero_mem _
  intro x hx
  have hh := hp hx.1
  rw [Submodule.mem_comap,project_eq_self _ (basic_le_Arel F) (compatible_Arel F) _ _ hx.2] at hh
  exact hh

theorem kernel_weight (m : ℕ) :
    LinearMap.ker (bar F) ⊓ (affine F).weights m = degree F m := by
  rw [bar_ker,exact_weight]

end GoncharovCut.Presentation.SourceAffine
open GoncharovCut.Presentation.SourceAffine
#print axioms degree_one
#print axioms cumulative
#print axioms recursive
#print axioms exact_weight
#print axioms kernel_weight
