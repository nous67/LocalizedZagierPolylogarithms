import GoncharovSpecFinal

/-!
# Degreewise description of the cumulative relation space

A relation of weight n+1 is exactly a difference of specializations of
one linear combination over the rational function field whose full cut
vanishes modulo the previous n degrees. Passing to the union of all
stages creates no extra relations in that degree.
-/
noncomputable section
namespace GoncharovCut.Presentation.Spec
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 320000

variable (F : Type*) [Field F]

theorem R_one : R 1 F = ⊥ := by
  rw [show (1:ℕ) = 0+1 from rfl,R,R]
  have hz : prim 1 (R 0 (RatFunc F)) = ⊥ := by
    rw [prim,affine_low _ 1 le_rfl,bot_inf_eq]
  rw [hz,Submodule.map_bot,sup_bot_eq]

def degreeRel (n : ℕ) : Submodule ℚ (A F) :=
  (prim (n+1) (R n (RatFunc F))).map (difference F)

theorem degreeRel_weight (n : ℕ) : degreeRel F n ≤ (affine F).weights (n+1) := by
  rintro _ ⟨x,hx,rfl⟩
  exact Submodule.sub_mem _ (sp_weights (finiteResidue (0:F)) _ hx.1)
    (sp_weights (finiteResidue (1:F)) _ hx.1)

theorem degreeRel_all (n : ℕ) : degreeRel F n ≤ allRel F := by
  rintro _ ⟨x,hx,rfl⟩
  exact R_le_all F _ (diff_mem hx)

theorem project_degree (n : ℕ) : allRel F ≤
    (degreeRel F n).comap (project (Arel F) (homogeneous_Arel F) (n+1)) := by
  apply allRel_le
  intro m x hx
  have hw : difference F x ∈ (affine F).weights (m+1) := degreeRel_weight F m ⟨x,hx,rfl⟩
  change project _ _ _ (difference F x) ∈ degreeRel F n
  by_cases he : m = n
  · subst m
    rw [project_eq_self _ (basic_le_Arel F) (compatible_Arel F) _ _ hw]
    exact ⟨x,hx,rfl⟩
  · rw [project_other F (show m+1 ≠ n+1 from fun e => he (Nat.succ.inj e)) hw]
    exact Submodule.zero_mem _

theorem allRel_weight (n : ℕ) :
    allRel F ⊓ (affine F).weights (n+1) = degreeRel F n := by
  refine le_antisymm (fun x hx => ?_) (le_inf (degreeRel_all F n) (degreeRel_weight F n))
  have hp := project_degree F n hx.1
  rw [Submodule.mem_comap,project_eq_self _ (basic_le_Arel F) (compatible_Arel F) _ _ hx.2] at hp
  exact hp

theorem zero_iff_difference (n : ℕ) (x : A F) (hx : x ∈ (affine F).weights (n+1)) :
    bar F x = 0 ↔ ∃ y : A (RatFunc F), y ∈ (affine (RatFunc F)).weights (n+1) ∧
      cutMod (R n (RatFunc F)) y = 0 ∧ atPoint (0:F) y - atPoint (1:F) y = x := by
  rw [← LinearMap.mem_ker,bar_ker]
  have he : x ∈ allRel F ↔ x ∈ allRel F ⊓ (affine F).weights (n+1) :=
    ⟨fun h => ⟨h,hx⟩,fun h => h.1⟩
  rw [he,allRel_weight]
  exact ⟨fun ⟨y,hy,e⟩ => ⟨y,hy.1,hy.2,e⟩,fun ⟨y,h₁,h₂,e⟩ => ⟨y,⟨h₁,h₂⟩,e⟩⟩

end GoncharovCut.Presentation.Spec
open GoncharovCut.Presentation.Spec
#print axioms R_one
#print axioms allRel_weight
#print axioms zero_iff_difference
