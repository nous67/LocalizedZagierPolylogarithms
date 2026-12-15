import GoncharovFiveBasic
import GoncharovSpecFinal

/-!
# Specializing weight-two symbols along a line

The two fixed vertices 1 and 0 in a classical word remain distinct under
specialization. This makes ordinary evaluation valid even when its last
vertex coalesces with one of them.
-/
noncomputable section
namespace GoncharovCut.Presentation.Spec
set_option maxHeartbeats 3700000
set_option synthInstance.maxHeartbeats 340000
set_option maxRecDepth 3000

variable {F : Type*} [Field F]

theorem affine_poly_one (F : Type*) [Field F] : (affine F).poly 2 1 = 0 := by
  have h := sparse_map (fun x : F => 1-x) (fun _ => (1:Fˣ))
    [none,some 0,none] (by decide)
  change -cor (Arel F) [1,0,1] = 0
  simpa [readList,label] using congrArg Neg.neg h

theorem atPoint_poly_two (a : F) {z : RatFunc F} (hz : z ∈ finiteRing a) :
    atPoint a ((affine (RatFunc F)).poly 2 z) =
      (affine F).poly 2 (res (finiteResidue a) z) := by
  change atPoint a (-cor (Arel (RatFunc F)) [1,0,z]) =
    -cor (Arel F) [1,0,res (finiteResidue a) z]
  rw [map_neg,atPoint,sp_cor,word_integral]
  · simp
  · intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact (finiteRing a).one_mem
    · exact (finiteRing a).zero_mem
    · exact hz
  · intro h
    have he := h 1 (by simp) 0 (by simp)
    rw [res_one,res_zero] at he
    exact one_ne_zero he

private theorem res_sub {K k : Type*} [Field K] [Field k] {O : ValuationSubring K}
    (r : O →+* k) {x y : K} (hx : x ∈ O) (hy : y ∈ O) :
    res r (x-y) = res r x - res r y := by
  apply eq_sub_iff_add_eq.mpr
  rw [← res_add r (O.toSubring.sub_mem hx hy) hy,sub_add_cancel]

theorem atPoint_five (a : F) {u v : RatFunc F} (hu : u ∈ finiteRing a)
    (hv : v ∈ finiteRing a) (hu0 : res (finiteResidue a) u ≠ 0)
    (hv1 : res (finiteResidue a) v ≠ 1) :
    atPoint a (five u v) = five (res (finiteResidue a) u) (res (finiteResidue a) v) := by
  have hu' : 1-u ∈ finiteRing a := (finiteRing a).toSubring.sub_mem (finiteRing a).one_mem hu
  have hv' : 1-v ∈ finiteRing a := (finiteRing a).toSubring.sub_mem (finiteRing a).one_mem hv
  have hn : res (finiteResidue a) (1-v) ≠ 0 := by
    rw [res_sub _ (finiteRing a).one_mem hv,res_one]
    exact sub_ne_zero.mpr hv1.symm
  have hd := finiteRing_div a hv hu hu0
  have he := finiteRing_div a hu' hv' hn
  have hp := (finiteRing a).mul_mem _ _ hd he
  rw [five,map_add,map_sub,map_add,map_sub,atPoint_poly_two a hu,atPoint_poly_two a hv,
    atPoint_poly_two a hd,atPoint_poly_two a hp,atPoint_poly_two a he,res_mul _ hd he,
    finiteResidue_div a hv hu hu0,finiteResidue_div a hu' hv' hn,
    res_sub _ (finiteRing a).one_mem hu,res_sub _ (finiteRing a).one_mem hv,res_one]
  rfl

def dilogPath (x y : F) : RatFunc F := RatFunc.C x + RatFunc.X * RatFunc.C (y-x)

theorem dilogPath_mem (a x y : F) : dilogPath x y ∈ finiteRing a :=
  (finiteRing a).add_mem _ _ (finiteRing_C a x)
    ((finiteRing a).mul_mem _ _ (finiteRing_X a) (finiteRing_C a _))

theorem dilogPath_res (a x y : F) :
    res (finiteResidue a) (dilogPath x y) = x + a * (y-x) := by
  rw [dilogPath,res_add _ (finiteRing_C a x)
    ((finiteRing a).mul_mem _ _ (finiteRing_X a) (finiteRing_C a _)),
    res_mul _ (finiteRing_X a) (finiteRing_C a _),finiteResidue_X,finiteResidue_C,finiteResidue_C]

theorem dilogPath_zero (x y : F) :
    res (finiteResidue (0:F)) (dilogPath x y) = x := by simp [dilogPath_res]

theorem dilogPath_one (x y : F) :
    res (finiteResidue (1:F)) (dilogPath x y) = y := by simp [dilogPath_res]

theorem five_endpoints (x y : F) (hx : x ≠ 0) (hx' : x ≠ 1) (hy' : y ≠ 1) :
    atPoint (0:F) (five (RatFunc.C x) (dilogPath x y)) -
      atPoint (1:F) (five (RatFunc.C x) (dilogPath x y)) = -five x y := by
  rw [atPoint_five _ (finiteRing_C _ _) (dilogPath_mem _ _ _) (by simpa using hx)
      (by rw [dilogPath_zero]; exact hx'),
    atPoint_five _ (finiteRing_C _ _) (dilogPath_mem _ _ _) (by simpa using hx)
      (by rw [dilogPath_one]; exact hy'),
    finiteResidue_C,finiteResidue_C,dilogPath_zero,dilogPath_one,
    five_diag x hx hx',affine_poly_one,zero_sub]

theorem bar_poly_two (F : Type*) [Field F] [Infinite F] (x : F) :
    bar F ((affine F).poly 2 x) = (formal F).poly 2 x := by
  change bar F (-cor (Arel F) [1,0,x]) = -cor (W F) [1,0,x]
  rw [map_neg,bar_cor]

theorem formal_poly_one (F : Type*) [Field F] [Infinite F] : (formal F).poly 2 1 = 0 := by
  rw [← bar_poly_two,affine_poly_one,map_zero]

end GoncharovCut.Presentation.Spec
open GoncharovCut.Presentation.Spec
#print axioms affine_poly_one
#print axioms atPoint_poly_two
#print axioms atPoint_five
#print axioms five_endpoints
#print axioms formal_poly_one
