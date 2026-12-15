import GoncharovTriAffine
import GoncharovTriQuadRes

/-!
# Specialization of the affine weight-three scalar functional

A single affine normalization makes all four vertices regular, with at
least two distinct residues unless the tuple was constant. The formula
for regular vertices then applies, and affine invariance removes the
normalization from the rational-function expression.
-/
noncomputable section
open GoncharovCut GoncharovCut.Presentation GoncharovCut.Presentation.Spec
namespace GoncharovBW
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 380000
set_option maxRecDepth 3600

private theorem flat_four {X Y : Type*} (f : X → Y) (a b c d : X) :
    Flat [a,b,c,d] f ↔ f a = f b ∧ f b = f c ∧ f c = f d := by
  constructor
  · exact fun h => ⟨h a (by simp) b (by simp),h b (by simp) c (by simp),
      h c (by simp) d (by simp)⟩
  · rintro ⟨ha,hb,hc⟩
    have he : ∀ x ∈ [a,b,c,d], f x = f d := by
      intro x hx
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> simp [ha,hb,hc]
    exact fun x hx y hy => (he x hx).trans (he y hy).symm

variable {F : Type} [Field F] (t : F) (P : F → ℝ)
  (h0 : P 0 = 0) (hi : ∀ x : F, P x⁻¹ = P x)

theorem affineT_atPoint (a b c d : RatFunc F) :
    affineT P h0 hi (atPoint t (cor (Arel (RatFunc F)) [a,b,c,d])) =
      quad (fun z => P (res (finiteResidue t) z)) a b c d := by
  by_cases he : a = b ∧ b = c ∧ c = d
  · rw [quad,if_pos he,cor_flat ((flat_four id a b c d).mpr he),map_zero,map_zero]
  let ρ := res (finiteResidue t)
  obtain ⟨m,u,hn⟩ := exists_normal (finiteResidue t) [a,b,c,d]
  let g := fun x => m*x+u
  have hne : ¬(ρ (g a) = ρ (g b) ∧ ρ (g b) = ρ (g c) ∧ ρ (g c) = ρ (g d)) := by
    intro h
    exact he ((flat_four id a b c d).mp (hn.separates
      ((flat_four (fun x => ρ (g x)) a b c d).mpr h)))
  have hne' : ¬(g a = g b ∧ g b = g c ∧ g c = g d) := by
    rintro ⟨h₁,h₂,h₃⟩
    exact hne ⟨congrArg ρ h₁,congrArg ρ h₂,congrArg ρ h₃⟩
  have hr := quadValue_res t P h0 hi (g a) (g b) (g c) (g d)
    (hn.integral a (by simp)) (hn.integral b (by simp))
    (hn.integral c (by simp)) (hn.integral d (by simp)) hne
  rw [atPoint,sp_cor,word_normal _ hn,reduced]
  simp only [List.map_cons,List.map_nil,affineT_cor]
  rw [← quad_map (fun z => P (ρ z)) m u hn.unit a b c d]
  change quad P (ρ (g a)) (ρ (g b)) (ρ (g c)) (ρ (g d)) =
    quad (fun z => P (ρ z)) (g a) (g b) (g c) (g d)
  rw [quad,if_neg hne,quad,if_neg hne']
  exact hr.symm

theorem affineT_atPoint_all (x : A (RatFunc F)) :
    affineT P h0 hi (atPoint t x) =
      affineT (fun z => P (res (finiteResidue t) z)) (by simp only [res_zero,h0])
        (fun z => by simp only [finite_res_inv,hi]) x := by
  let Q := fun z => P (res (finiteResidue t) z)
  have hQ0 : Q 0 = 0 := by rw [show Q 0 = P (res (finiteResidue t) 0) from rfl,res_zero,h0]
  have hQi (z) : Q z⁻¹ = Q z := by unfold Q; rw [finite_res_inv,hi]
  have he : (affineT P h0 hi).comp (atPoint t) = affineT Q hQ0 hQi := by
    apply quotient_ext
    intro L
    rw [LinearMap.comp_apply]
    by_cases hl : L.length = 4
    · match L with
      | [a,b,c,d] => rw [affineT_atPoint,affineT_cor]
      | [] | [_] | [_,_] | [_,_,_] | _::_::_::_::_::_ => simp at hl
    obtain ⟨m,u,hn⟩ := exists_normal (finiteResidue t) L
    rw [atPoint,sp_cor,word_normal _ hn,reduced,affineT_list,affineT_list,
      quadWord_other _ _ (by rwa [List.length_map]),quadWord_other _ L hl]
  exact LinearMap.congr_fun he x

end GoncharovBW
open GoncharovBW
#print axioms affineT_atPoint
#print axioms affineT_atPoint_all
