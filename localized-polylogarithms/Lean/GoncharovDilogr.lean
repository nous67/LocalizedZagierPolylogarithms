import GoncharovDilogrPath
import GoncharovFiveCut

/-!
# The five-term relation from specialization

Over the rational function field, fix the first argument and move the
second along the line from the first to its prescribed value. The full
cut vanishes along the line. Its endpoints differ by a weight-two
specialization relation, and the diagonal endpoint vanishes.
-/
noncomputable section
namespace GoncharovCut.Presentation.Spec
set_option maxHeartbeats 3700000
set_option synthInstance.maxHeartbeats 340000
set_option maxRecDepth 3000

variable {F : Type*} [Field F]

theorem five_path_primitive (x y : F) (hx : x ≠ 0) (hx' : x ≠ 1) (hy : y ≠ 0)
    (hy' : y ≠ 1) (hxy : x ≠ y) :
    five (RatFunc.C x) (dilogPath x y) ∈ prim 2 (R 1 (RatFunc F)) := by
  have h0 : dilogPath x y ≠ 0 := by
    intro h
    exact hy ((dilogPath_one x y).symm.trans (by rw [h,res_zero]))
  have h1 : dilogPath x y ≠ 1 := by
    intro h
    exact hy' ((dilogPath_one x y).symm.trans (by rw [h,res_one]))
  have hdiff : RatFunc.C x ≠ dilogPath x y := by
    intro h
    exact hxy ((finiteResidue_C (1:F) x).symm.trans (by rw [h,dilogPath_one]))
  have hc : RatFunc.C x ≠ 0 := (map_ne_zero RatFunc.C).mpr hx
  have hc' : RatFunc.C x ≠ 1 := fun h => hx' (RatFunc.C.injective (h.trans (map_one _).symm))
  refine ⟨five_weight _ _,LinearMap.mem_ker.mpr ?_⟩
  rw [cutMod,LinearMap.comp_apply,five_cut _ _ hc hc' h0 h1 hdiff,map_zero]

theorem five_relation (x y : F) (hx : x ≠ 0) (hx' : x ≠ 1) (hy : y ≠ 0)
    (hy' : y ≠ 1) (hxy : x ≠ y) : five x y ∈ R 2 F := by
  have h := diff_mem (n := 1) (five_path_primitive x y hx hx' hy hy' hxy)
  rw [five_endpoints x y hx hx' hy'] at h
  exact (R 2 F).neg_mem_iff.mp h

theorem five_bar (x y : F) (hx : x ≠ 0) (hx' : x ≠ 1) (hy : y ≠ 0)
    (hy' : y ≠ 1) (hxy : x ≠ y) : bar F (five x y) = 0 := by
  rw [← LinearMap.mem_ker,bar_ker]
  exact R_le_all F 2 (five_relation x y hx hx' hy hy' hxy)

theorem five_term [Infinite F] (x y : F) (hx : x ≠ 0) (hx' : x ≠ 1) (hy : y ≠ 0)
    (hy' : y ≠ 1) (hxy : x ≠ y) :
    (formal F).poly 2 x - (formal F).poly 2 y + (formal F).poly 2 (y / x) -
      (formal F).poly 2 (y / x * ((1-x) / (1-y))) + (formal F).poly 2 ((1-x) / (1-y)) = 0 := by
  simpa only [five,map_add,map_sub,bar_poly_two] using five_bar x y hx hx' hy hy' hxy

end GoncharovCut.Presentation.Spec
open GoncharovCut.Presentation.Spec
#print axioms five_path_primitive
#print axioms five_relation
#print axioms five_bar
#print axioms five_term
