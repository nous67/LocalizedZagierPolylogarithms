import GoncharovDepthCap

/-!
# The one-parameter family for testing the depth bound

Translation makes the initial vertex one. Multiplying all other
vertices by a common parameter gives a family whose specialization
at zero is sparse. The path requires no genericity of the vertices.
-/
noncomputable section
open scoped Classical
namespace GoncharovCut.Presentation.Spec
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 360000
set_option maxRecDepth 3300

variable {F : Type*} [Field F]

def capPath (L : List F) : List (RatFunc F) :=
  1 :: L.map (fun a => RatFunc.X * RatFunc.C a)

theorem capPath_eval (L : List F) (b : F) :
    (capPath L).map (res (finiteResidue b)) = 1 :: L.map (fun a => b * a) := by
  simp only [capPath,List.map_cons,List.map_map,res_one]
  congr 1
  apply List.map_congr_left
  intro a _
  simp only [Function.comp_apply,res_mul _ (finiteRing_X b) (finiteRing_C b a),
    finiteResidue_X,finiteResidue_C]

theorem capPath_at (L : List F) (b : F) (h : ¬ Flat (1 :: L.map (fun a => b * a)) id) :
    atPoint b (cor (Arel (RatFunc F)) (capPath L)) =
      cor (Arel F) (1 :: L.map (fun a => b * a)) := by
  rw [atPoint,sp_cor,word_integral,capPath_eval]
  · intro x hx
    simp only [capPath,List.mem_cons,List.mem_map] at hx
    rcases hx with rfl|⟨a,_,rfl⟩
    · exact (finiteRing b).one_mem
    · exact (finiteRing b).mul_mem _ _ (finiteRing_X b) (finiteRing_C b a)
  · intro hh
    apply h
    rw [← capPath_eval]
    intro x hx y hy
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hx
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hy
    exact hh a ha b hb

theorem capPath_zero (L : List F) (hL : L ≠ []) :
    atPoint (0:F) (cor (Arel (RatFunc F)) (capPath L)) = 0 := by
  rw [capPath_at]
  · have h := (affine F).sparse (fun _ => 1)
      (some 0 :: L.map (fun _ => none)) (by simp [nz])
    change cor (Arel F) (readList (fun _ => (1:Fˣ)) (some 0 :: L.map (fun _ => none))) = 0 at h
    simpa only [readList,List.map_cons,List.map_map,Function.comp_def,label,
      Units.val_one,zero_mul] using h
  · cases L with
    | nil => exact (hL rfl).elim
    | cons a L =>
      intro hh
      have he := hh 1 (by simp) 0 (by simp)
      exact one_ne_zero he

theorem capPath_one (L : List F) (h : ¬ Flat (1 :: L) id) :
    atPoint (1:F) (cor (Arel (RatFunc F)) (capPath L)) = cor (Arel F) (1 :: L) := by
  have he : L.map (fun a => (1:F)*a) = L := by simp
  rw [capPath_at,he]
  rwa [he]

variable (F) [Infinite F]

theorem weights_by_head (n : ℕ) (b : F) (P : Submodule ℚ (Space (W F)))
    (h : ∀ L : List F, L.length = n → cor (W F) (b :: L) ∈ P) :
    (formal F).weights n ≤ P := by
  have aux (T : List F) (hT : T.length = n+1) : cor (W F) T ∈ P := by
    cases T with
    | nil => simp at hT
    | cons a T =>
      rw [← translate (W F) (Arel_le_W F) (b-a),List.map_cons,show a+(b-a)=b by abel]
      exact h _ (by simpa using hT)
  apply Submodule.span_le.mpr
  rintro _ ⟨e,L,hl,rfl⟩
  exact aux (readList e L) (by rw [readList,List.length_map,hl])

/-- A translation gives the unconditional bound n−1 in weight n. -/
theorem depth_pred_top (n : ℕ) : (formal F).D n (n-1) = ⊤ := by
  apply (shallow_top_iff F n _).mpr
  apply weights_by_head F n 0
  intro L hL
  obtain ⟨e,M,rfl⟩ := exists_readList L
  rw [readList,List.length_map] at hL
  have hn : nz M ≤ M.length := List.length_filter_le _ _
  refine ⟨cor (Arel F) (0 :: readList e M),?_,bar_cor F _⟩
  refine Submodule.subset_span ⟨e,none::M,by simp [hL],?_,rfl⟩
  have he : nz (none :: M) = nz M := by simp [nz]
  omega

end GoncharovCut.Presentation.Spec
open GoncharovCut.Presentation.Spec
#print axioms capPath_zero
#print axioms capPath_one
#print axioms depth_pred_top
