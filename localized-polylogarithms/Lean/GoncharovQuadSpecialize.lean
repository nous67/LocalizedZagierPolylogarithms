import GoncharovSpecFinal

/-!
# Specialization of classical symbols of weight three

For a regular argument the vertices 1 and 0 keep the reduced word
nonconstant. At a pole, normalizing by the inverse argument leaves
only the final vertex nonzero. The sparse relation kills this word,
agreeing with the zero value of the totalized residue.
-/
namespace GoncharovCut.Presentation.Spec
set_option maxHeartbeats 2700000
set_option synthInstance.maxHeartbeats 330000
set_option maxRecDepth 3000

theorem affine_three_zero (F : Type) [Field F] : (affine F).poly 3 0 = 0 := by
  change -cor (Arel F) [1,0,0,0] = 0
  have h := (affine F).sparse (fun _ => 1) [some 0,none,none,none] (by decide)
  exact neg_eq_zero.mpr h

theorem bar_poly_three (F : Type) [Field F] [Infinite F] (x : F) :
    bar F ((affine F).poly 3 x) = (formal F).poly 3 x := by
  change bar F (-cor (Arel F) [1,0,0,x]) = -cor (W F) [1,0,0,x]
  rw [map_neg,bar_cor]

theorem formal_three_zero (F : Type) [Field F] [Infinite F] :
    (formal F).poly 3 0 = 0 := by
  rw [← bar_poly_three,affine_three_zero,map_zero]

variable {F : Type} [Field F]

theorem atPoint_poly_three (a : F) (x : RatFunc F) :
    atPoint a ((affine (RatFunc F)).poly 3 x) =
      (affine F).poly 3 (res (finiteResidue a) x) := by
  change atPoint a (-cor (Arel (RatFunc F)) [1,0,0,x]) = _
  rw [map_neg,atPoint,sp_cor]
  by_cases hx : x ∈ finiteRing a
  · change -word _ [1,0,0,x] = -cor (Arel F) [1,0,0,res (finiteResidue a) x]
    rw [word_integral]
    · simp
    · intro y hy
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
      rcases hy with rfl|rfl|rfl|rfl
      · exact (finiteRing a).one_mem
      · exact (finiteRing a).zero_mem
      · exact (finiteRing a).zero_mem
      · exact hx
    · intro h
      have he := h 1 (by simp) 0 (by simp)
      simp at he
  have hn : x ≠ 0 := by rintro rfl; exact hx (finiteRing a).zero_mem
  have hi : x⁻¹ ∈ finiteRing a := ((finiteRing a).mem_or_inv_mem x).resolve_left hx
  have hz : res (finiteResidue a) x⁻¹ = 0 := by
    by_contra he
    have hh := (finiteRing_inverse_iff a hi (inv_ne_zero hn)).mpr he
    exact hx (by simpa using hh)
  have hnorm : Normal (finiteResidue a) [1,0,0,x] x⁻¹ 0 := by
    refine ⟨inv_ne_zero hn,?_,?_⟩
    · intro y hy
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
      rcases hy with rfl|rfl|rfl|rfl
      · simpa using hi
      · simp
      · simp
      · rw [add_zero, inv_mul_cancel₀ hn]
        exact (finiteRing a).one_mem
    · intro h
      have he := h x (by simp) 0 (by simp)
      simp [hn] at he
  have hr : res (finiteResidue a) x = 0 := by rw [res,dif_neg hx]
  rw [hr,affine_three_zero,word_normal _ hnorm,reduced]
  simp only [List.map_cons,List.map_nil,mul_one,mul_zero,add_zero,hz,
    res_zero,inv_mul_cancel₀ hn,res_one,neg_eq_zero]
  exact (affine F).sparse (fun _ => 1) [none,none,none,some 0] (by decide)

theorem poly_specializes (a : F) (x : RatFunc F) :
    ∃ y : F, atPoint a ((affine (RatFunc F)).poly 3 x) = (affine F).poly 3 y :=
  ⟨_,atPoint_poly_three a x⟩

end GoncharovCut.Presentation.Spec
open GoncharovCut.Presentation.Spec
#print axioms atPoint_poly_three
#print axioms poly_specializes
#print axioms bar_poly_three
#print axioms formal_three_zero
