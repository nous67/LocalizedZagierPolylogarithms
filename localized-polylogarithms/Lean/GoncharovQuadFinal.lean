import GoncharovQuadReduce
import GoncharovQuadPath
import GoncharovQuadDescent
import GoncharovQuadDiagonal
import GoncharovQuadInversion

/-!
# Unconditional depth in weight three over an infinite field

A quadratic path connects the given quadrilateral to a classical one,
and is pairwise distinct at a third point. The corrected quadrilateral
has zero full cut over the function field. Specializing the correction
gives five classical terms at each end, even when a ratio acquires a pole.
-/
noncomputable section
open scoped Classical
namespace GoncharovCut.Presentation.Spec
set_option maxHeartbeats 5600000
set_option synthInstance.maxHeartbeats 440000
set_option synthInstance.maxSize 860
set_option maxRecDepth 4100
variable (F : Type) [Field F] [Infinite F]
local instance quadRatInfinite : Infinite (RatFunc F) :=
  Infinite.of_injective (RatFunc.C : F →+* RatFunc F) (RatFunc.C : F →+* RatFunc F).injective

def threeSpan := Submodule.span ℚ (Set.range fun x : Fˣ => (formal F).poly 3 x)

theorem three_mem (x : F) : (formal F).poly 3 x ∈ threeSpan F := by
  by_cases hx : x = 0
  · rw [hx,formal_three_zero]
    exact Submodule.zero_mem _
  exact Submodule.subset_span ⟨Units.mk0 x hx,rfl⟩

theorem correction_mem (t : F) (a b c d : RatFunc F) :
    bar F (atPoint t (correction3 a b c d)) ∈ threeSpan F := by
  simp only [correction3,map_add,map_sub,atPoint_poly_three,bar_poly_three]
  apply Submodule.sub_mem
  · exact three_mem F _
  · repeat' first | apply Submodule.add_mem | exact three_mem F _

theorem quad_mem (a b c d : F) : cor (W F) [a,b,c,d] ∈ threeSpan F := by
  by_cases he : a = b ∧ a = c ∧ a = d
  · obtain ⟨rfl,rfl,rfl⟩ := he
    have hz : cor (W F) [0,0,0,0] = 0 :=
      (formal F).sparse (fun _ => 1) [none,none,none,none] (by decide)
    rw [← translate (W F) (Arel_le_W F) (-a) [a,a,a,a]]
    simp only [List.map_cons,List.map_nil,add_neg_cancel,hz,Submodule.zero_mem]
  obtain ⟨u,v,s,t,huv,hus,hut,hvs,hvt,hst,h0,h1⟩ := quad_path a b c d he
  have hid := quad_diff F (flatten3 u v s t) (flatten_weight _ _ _ _)
      (flatten_cut _ _ _ _ huv hus hut hvs hvt hst)
  simp only [flatten3,map_add,h0,h1,bar_cor] at hid
  have hbase : cor (W F) [1,0,0,1] ∈ threeSpan F :=
    (threeSpan F).neg_mem_iff.mp (three_mem F 1)
  have eq := (eq_sub_iff_add_eq.mpr hid.symm)
  rw [eq]
  exact (threeSpan F).sub_mem ((threeSpan F).add_mem hbase (correction_mem F 0 u v s t))
    (correction_mem F 1 u v s t)

theorem weight_three_le : (formal F).weights 3 ≤ threeSpan F := by
  apply Submodule.span_le.mpr
  rintro _ ⟨e,L,hl,rfl⟩
  match L with
  | [a,b,c,d] => exact quad_mem F (label e a) (label e b) (label e c) (label e d)
  | [] | [_] | [_,_] | [_,_,_] | _::_::_::_::_::_ => simp at hl

theorem weight_three_diagonal :
    Submodule.span ℚ (Set.range ((formal F).diagonal (degree 1) (lower 1) id)) = ⊤ :=
  quad_diagonal F (weight_three_le F) (formal_three_inv F)

theorem weight_three_depth :
    (formal F).depthResult 1 id (independent F) (anti F) (jacobi F) :=
  (formal F).depthResult_of_generation 1 id (weight_three_diagonal F)
    (independent F) (anti F) (jacobi F)

theorem weight_three_lie (k : ℕ) :
    (formal F).lieConclusion (degree 1) 3 k (independent F) (anti F) (jacobi F) :=
  ((weight_three_depth F (Fin.last 1)).2.2 k).2.1

end GoncharovCut.Presentation.Spec
open GoncharovCut.Presentation.Spec
#print axioms correction_mem
#print axioms quad_mem
#print axioms weight_three_le
#print axioms weight_three_diagonal
#print axioms weight_three_depth
#print axioms weight_three_lie
