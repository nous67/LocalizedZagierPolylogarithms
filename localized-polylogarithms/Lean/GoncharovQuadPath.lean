import GoncharovDilogrPath

/-!
# Distinct rational paths with prescribed endpoints

A quadratic correction vanishing at 0 and 1 makes the four values
distinct at a third point. At each endpoint the tuple is nonconstant,
so the specialization of the correlator uses ordinary evaluation.
-/
noncomputable section
open scoped Classical
namespace GoncharovCut.Presentation.Spec
set_option maxHeartbeats 2800000
set_option synthInstance.maxHeartbeats 320000
set_option maxRecDepth 3100

variable {F : Type*} [Field F]

private def path (s x y u : F) : RatFunc F :=
  dilogPath x y + RatFunc.X * dilogPath 1 0 *
    RatFunc.C ((u - (x + s*(y-x))) / (s*(1-s)))

private theorem path_mem (s x y u t : F) : path s x y u ∈ finiteRing t :=
  (finiteRing t).add_mem _ _ (dilogPath_mem _ _ _)
    ((finiteRing t).mul_mem _ _
      ((finiteRing t).mul_mem _ _ (finiteRing_X _) (dilogPath_mem _ _ _)) (finiteRing_C _ _))

private theorem path_res (s x y u t : F) :
    res (finiteResidue t) (path s x y u) =
      x + t*(y-x) + t*(1-t)*((u - (x + s*(y-x))) / (s*(1-s))) := by
  have hm := (finiteRing t).mul_mem _ _ (finiteRing_X t) (dilogPath_mem t 1 0)
  rw [path,res_add _ (dilogPath_mem t x y)
    ((finiteRing t).mul_mem _ _ hm (finiteRing_C t _)),
    res_mul _ hm (finiteRing_C t _),res_mul _ (finiteRing_X t) (dilogPath_mem t 1 0),
    finiteResidue_X,finiteResidue_C,dilogPath_res,dilogPath_res]
  ring

private theorem path_third (s x y u : F) (hs : s ≠ 0) (hs' : s ≠ 1) :
    res (finiteResidue s) (path s x y u) = u := by
  rw [path_res,mul_div_cancel₀ _ (mul_ne_zero hs (sub_ne_zero.mpr hs'.symm)),add_sub_cancel]

private theorem quad_eval (t : F) (A B C D : RatFunc F)
    (hA : A ∈ finiteRing t) (hB : B ∈ finiteRing t)
    (hC : C ∈ finiteRing t) (hD : D ∈ finiteRing t)
    (hne : ¬ (res (finiteResidue t) A = res (finiteResidue t) B ∧
      res (finiteResidue t) A = res (finiteResidue t) C ∧
      res (finiteResidue t) A = res (finiteResidue t) D)) :
    atPoint t (cor (Arel (RatFunc F)) [A,B,C,D]) =
      cor (Arel F) [res (finiteResidue t) A,res (finiteResidue t) B,
        res (finiteResidue t) C,res (finiteResidue t) D] := by
  rw [atPoint,sp_cor,word_integral]
  · rfl
  · intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact hA
    · exact hB
    · exact hC
    · exact hD
  · intro h
    exact hne ⟨h A (by simp) B (by simp),h A (by simp) C (by simp),
      h A (by simp) D (by simp)⟩

theorem quad_path [Infinite F] (a b c d : F) (hne : ¬ (a=b ∧ a=c ∧ a=d)) :
    ∃ A' B' C' D' : RatFunc F,
      A' ≠ B' ∧ A' ≠ C' ∧ A' ≠ D' ∧ B' ≠ C' ∧ B' ≠ D' ∧ C' ≠ D' ∧
      atPoint (0:F) (cor (Arel (RatFunc F)) [A',B',C',D']) = cor (Arel F) [1,0,0,1] ∧
      atPoint (1:F) (cor (Arel (RatFunc F)) [A',B',C',D']) = cor (Arel F) [a,b,c,d] := by
  obtain ⟨s,hs⟩ := Infinite.exists_notMem_finset ({0,1} : Finset F)
  simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hs
  let e := Infinite.natEmbedding F
  have hdiff {x y x' y' : F} {i j : ℕ} (h : i ≠ j) :
      path s x y (e i) ≠ path s x' y' (e j) := by
    intro he
    apply h
    exact e.injective ((path_third s x y _ hs.1 hs.2).symm.trans
      ((congrArg (res (finiteResidue s)) he).trans (path_third s x' y' _ hs.1 hs.2)))
  refine ⟨path s 1 a (e 0),path s 0 b (e 1),path s 0 c (e 2),path s 1 d (e 3),
    hdiff (by decide),hdiff (by decide),hdiff (by decide),
    hdiff (by decide),hdiff (by decide),hdiff (by decide),?_,?_⟩
  · rw [quad_eval _ _ _ _ _ (path_mem _ _ _ _ _) (path_mem _ _ _ _ _) (path_mem _ _ _ _ _) (path_mem _ _ _ _ _)]
    · simp [path_res]
    · simp [path_res]
  · rw [quad_eval _ _ _ _ _ (path_mem _ _ _ _ _) (path_mem _ _ _ _ _) (path_mem _ _ _ _ _) (path_mem _ _ _ _ _)]
    · simp [path_res]
    · simpa only [path_res,one_mul,sub_self,mul_zero,zero_mul,add_zero,add_sub_cancel] using hne

end GoncharovCut.Presentation.Spec
#print axioms GoncharovCut.Presentation.Spec.quad_path
