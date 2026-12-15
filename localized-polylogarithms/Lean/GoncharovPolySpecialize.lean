import GoncharovQuadInversion

/-!
# Specializing classical symbols in every weight at least two

At a pole, normalize by the inverse argument. Only the last vertex then
has a nonzero residue. The resulting sparse word vanishes, which agrees
with the classical symbol at zero.
-/
namespace GoncharovCut.Presentation.Spec
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 340000
set_option maxRecDepth 3400

variable (F : Type) [Field F]

theorem affine_poly_zero (m : ℕ) : (affine F).poly (m+2) 0 = 0 := by
  change -cor (Arel F) (1 :: (List.replicate (m+1) 0 ++ [0])) = 0
  have h := (affine F).sparse (fun _ => 1)
    (some 0 :: (List.replicate (m+1) none ++ [none])) (by simp [nz])
  apply neg_eq_zero.mpr
  simpa only [readList,List.map_cons,List.map_append,List.map_replicate,List.map_nil,
    label,Units.val_one] using h

theorem bar_poly [Infinite F] (m : ℕ) (x : F) :
    bar F ((affine F).poly (m+2) x) = (formal F).poly (m+2) x := by
  change bar F (-cor (Arel F) (1 :: (List.replicate (m+1) 0 ++ [x]))) =
    -cor (W F) (1 :: (List.replicate (m+1) 0 ++ [x]))
  rw [map_neg,bar_cor]

theorem formal_poly_at_zero [Infinite F] (m : ℕ) : (formal F).poly (m+2) 0 = 0 := by
  rw [← bar_poly,affine_poly_zero,map_zero]

variable {F}

private theorem inverse_regular (a : F) (x : RatFunc F)
    (h : res (finiteResidue a) x ≠ 0) :
    res (finiteResidue a) x⁻¹ = (res (finiteResidue a) x)⁻¹ := by
  have hm : x ∈ finiteRing a := by
    by_contra hn
    exact h (by rw [res,dif_neg hn])
  rw [← one_div,finiteResidue_div a (finiteRing a).one_mem hm h,res_one,one_div]

theorem finite_res_inv (a : F) (x : RatFunc F) :
    res (finiteResidue a) x⁻¹ = (res (finiteResidue a) x)⁻¹ := by
  by_cases h : res (finiteResidue a) x ≠ 0
  · exact inverse_regular a x h
  by_cases h' : res (finiteResidue a) x⁻¹ ≠ 0
  · have he := inverse_regular a x⁻¹ h'
    rw [inv_inv] at he
    rw [he,inv_inv]
  · rw [not_ne_iff.mp h,not_ne_iff.mp h',inv_zero]

theorem atPoint_poly (m : ℕ) (a : F) (x : RatFunc F) :
    atPoint a ((affine (RatFunc F)).poly (m+2) x) =
      (affine F).poly (m+2) (res (finiteResidue a) x) := by
  change atPoint a (-cor (Arel (RatFunc F)) (1 :: (List.replicate (m+1) 0 ++ [x]))) = _
  rw [map_neg,atPoint,sp_cor]
  by_cases hx : x ∈ finiteRing a
  · change -word _ (1 :: (List.replicate (m+1) 0 ++ [x])) =
      -cor (Arel F) (1 :: (List.replicate (m+1) 0 ++ [res (finiteResidue a) x]))
    rw [word_integral]
    · simp
    · intro y hy
      simp at hy
      rcases hy with rfl|rfl|rfl
      · exact (finiteRing a).one_mem
      · exact (finiteRing a).zero_mem
      · exact hx
    · intro h
      have he := h 1 (by simp) 0 (by simp)
      simp at he
  have hn : x ≠ 0 := by rintro rfl; exact hx (finiteRing a).zero_mem
  have hi : x⁻¹ ∈ finiteRing a := ((finiteRing a).mem_or_inv_mem x).resolve_left hx
  have hr : res (finiteResidue a) x = 0 := by rw [res,dif_neg hx]
  have hnorm : Normal (finiteResidue a) (1 :: (List.replicate (m+1) 0 ++ [x])) x⁻¹ 0 := by
    refine ⟨inv_ne_zero hn,?_,?_⟩
    · intro y hy
      simp at hy
      rcases hy with rfl|rfl|rfl
      · simpa using hi
      · simp
      · rw [add_zero,inv_mul_cancel₀ hn]
        exact (finiteRing a).one_mem
    · intro h
      have he := h x (by simp) 0 (by simp)
      simp [hn] at he
  rw [hr,affine_poly_zero,word_normal _ hnorm,reduced]
  simp only [List.map_cons,List.map_append,List.map_replicate,List.map_nil,
    mul_one,mul_zero,add_zero,finite_res_inv,hr,inv_zero,res_zero,inv_mul_cancel₀ hn,
    res_one,neg_eq_zero]
  have he := (affine F).sparse (fun _ => 1)
    (none :: (List.replicate (m+1) none ++ [some 0])) (by simp [nz])
  simpa only [readList,List.map_cons,List.map_append,List.map_replicate,List.map_nil,
    label,Units.val_one] using he

end GoncharovCut.Presentation.Spec
open GoncharovCut.Presentation.Spec
#print axioms affine_poly_zero
#print axioms bar_poly
#print axioms formal_poly_at_zero
#print axioms finite_res_inv
#print axioms atPoint_poly
