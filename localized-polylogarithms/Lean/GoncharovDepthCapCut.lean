import GoncharovDepthCapPath

/-!
# Testing a depth bound on a single family of full cuts

It suffices to express the full cuts of [1, t a₁, …, t aₙ] as full cuts
of depth at most k over F(t). The difference is primitive for the full
cut. Its two specializations agree in the formal quotient, and at zero
the original word vanishes. There is no separate hypothesis about
the depth of primitives.
-/
noncomputable section
open scoped Classical
namespace GoncharovCut.Presentation.Spec
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 380000
set_option maxRecDepth 3400

variable (F : Type*) [Field F] [Infinite F]
local instance capRatInfinite : Infinite (RatFunc F) :=
  Infinite.of_injective (RatFunc.C : F →+* RatFunc F) (RatFunc.C : F →+* RatFunc F).injective

def shallowCuts (n k : ℕ) : Submodule ℚ (Full.Square (W F)) :=
  ((shallow F n k).map (bar F)).map (Full.descend (W F) (fullCompatible F))

def CutBound (n k : ℕ) : Prop :=
  ((formal F).weights n).map (Full.descend (W F) (fullCompatible F)) ≤ shallowCuts F n k

theorem cutBound_of_top (n k : ℕ) (h : (formal F).D n k = ⊤) : CutBound F n k :=
  Submodule.map_mono ((shallow_top_iff F n k).mp h)

/-- Correcting one full cut gives membership of the specialization
difference in the image of the prescribed depth step. -/
theorem shallow_difference (n k : ℕ) (y : A (RatFunc F))
    (hy : y ∈ (affine (RatFunc F)).weights (n+1))
    (hc : Full.descend _ (fullCompatible (RatFunc F)) (bar (RatFunc F) y) ∈
      shallowCuts (RatFunc F) (n+1) k) :
    bar F (atPoint 1 y) - bar F (atPoint 0 y) ∈ (shallow F (n+1) k).map (bar F) := by
  obtain ⟨_,⟨c,hc,rfl⟩,he⟩ := hc
  have hd := diff_of_full F n (y-c)
    (Submodule.sub_mem _ hy (shallow_le (RatFunc F) (n+1) k hc))
    (by rw [map_sub,map_sub,he,sub_self])
  simp only [map_sub] at hd
  have hdiff : bar F (atPoint 1 y) - bar F (atPoint 0 y) =
      bar F (atPoint 1 c) - bar F (atPoint 0 c) := by
    calc
      _ = (bar F (atPoint 1 y) - bar F (atPoint 1 c)) -
          (bar F (atPoint 0 y) - bar F (atPoint 0 c)) +
          (bar F (atPoint 1 c) - bar F (atPoint 0 c)) := by abel
      _ = _ := by rw [hd,sub_self,zero_add]
  rw [hdiff,← map_sub]
  exact ⟨_,Submodule.sub_mem _ (sp_shallow (finiteResidue (1:F)) _ _ hc)
    (sp_shallow (finiteResidue (0:F)) _ _ hc),rfl⟩

theorem depth_top_of_path_cuts (n k : ℕ)
    (h : ∀ L : List F, L.length = n+1 → ¬ Flat (1::L) id →
      Full.cut (W (RatFunc F)) (capPath L) ∈ shallowCuts (RatFunc F) (n+1) k) :
    (formal F).D (n+1) k = ⊤ := by
  apply (shallow_top_iff F _ _).mpr
  apply weights_by_head F (n+1) 1
  intro L hL
  by_cases hf : Flat (1::L) id
  · rw [← bar_cor,cor_flat hf,map_zero]
    exact Submodule.zero_mem _
  have he := shallow_difference F n k (cor (Arel (RatFunc F)) (capPath L))
    ((affine (RatFunc F)).cor_mem_weights (by simp [capPath,hL]))
    (by rw [bar_cor,Full.descend_cor]; exact h L hL hf)
  rwa [capPath_zero L (by rintro rfl; simp at hL),capPath_one L hf,map_zero,sub_zero,bar_cor] at he

theorem depth_top_of_cut_bound (n k : ℕ) (h : CutBound (RatFunc F) (n+1) k) :
    (formal F).D (n+1) k = ⊤ := by
  apply depth_top_of_path_cuts F n k
  intro L hL _
  apply h
  exact ⟨cor (W (RatFunc F)) (capPath L),
    (formal (RatFunc F)).cor_mem_weights (by simp [capPath,hL]),Full.descend_cor _ _ _⟩

end GoncharovCut.Presentation.Spec
open GoncharovCut.Presentation.Spec
#print axioms cutBound_of_top
#print axioms shallow_difference
#print axioms depth_top_of_path_cuts
#print axioms depth_top_of_cut_bound

namespace GoncharovCut.Presentation.Spec
open scoped Classical
noncomputable section
universe u
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 380000
set_option maxRecDepth 3400

local instance ratInfiniteCap {F : Type u} [Field F] [Infinite F] : Infinite (RatFunc F) :=
  Infinite.of_injective (RatFunc.C : F →+* RatFunc F) (RatFunc.C : F →+* RatFunc F).injective

/-- The only moving tuples to test in weight m have a single fixed
vertex one and a common scale t on the remaining m vertices. -/
def PathCutBound (F : Type u) [Field F] [Infinite F] (m k : ℕ) : Prop :=
  ∀ L : List F, L.length = m → ¬ Flat (1::L) id →
    Full.cut (W (RatFunc F)) (capPath L) ∈ shallowCuts (RatFunc F) m k

theorem depth_iff_path_cuts (m k : ℕ) :
    (∀ (F : Type u) [Field F] [Infinite F], (formal F).D m k = ⊤) ↔
      (∀ (F : Type u) [Field F] [Infinite F], PathCutBound F m k) := by
  constructor
  · intro h F _ _ L hL _
    apply cutBound_of_top (RatFunc F) m k (h (RatFunc F))
    exact ⟨cor (W (RatFunc F)) (capPath L),
      (formal (RatFunc F)).cor_mem_weights (by simp [capPath,hL]),Full.descend_cor _ _ _⟩
  · intro h F _ _
    cases m with
    | zero =>
      apply top_unique
      have he := depth_pred_top F 0
      rw [← he]
      exact (formal F).monotone_depth _ _ (Nat.zero_le k)
    | succ n => exact depth_top_of_path_cuts F n k (h F)

theorem depth_cap_iff (m : ℕ) :
    (∀ (F : Type u) [Field F] [Infinite F], (formal F).D m (m/2) = ⊤) ↔
      (∀ (F : Type u) [Field F] [Infinite F], PathCutBound F m (m/2)) :=
  depth_iff_path_cuts m (m/2)

end
end GoncharovCut.Presentation.Spec
#print axioms GoncharovCut.Presentation.Spec.depth_cap_iff
