import GoncharovRatSpecInfinity
import GoncharovSpecMap

/-!
# Specialization of all affine weights over the rational function field

The affine part uses simultaneous translation and scaling. A two-letter
word needs the logarithm of the leading coefficient of its difference,
including when that difference has a zero or pole. Constants specialize
to themselves in both summands, even for a flat word.
-/
noncomputable section
namespace GoncharovCut.Presentation
set_option maxHeartbeats 2400000
variable {F : Type*} [Field F]

namespace Spec

theorem word_constants {O : ValuationSubring (RatFunc F)} (r : O →+* F)
    (hC : ∀ x, RatFunc.C x ∈ O) (hr : ∀ x, res r (RatFunc.C x) = x) (L : List F) :
    word r (L.map RatFunc.C) = cor (Arel F) L := by
  have hn : Normal r (L.map RatFunc.C) 1 0 := by
    refine ⟨one_ne_zero,?_,?_⟩
    · intro z hz
      obtain ⟨x,_,rfl⟩ := List.mem_map.mp hz
      rw [one_mul,add_zero]
      exact hC x
    · intro h x hx y hy
      obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hx
      obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hy
      have he := h _ (List.mem_map_of_mem hu) _ (List.mem_map_of_mem hv)
      simp only [one_mul,add_zero,hr] at he
      exact congrArg RatFunc.C he
  rw [word_normal r hn]
  simp [reduced,List.map_map,Function.comp_def,hr]

@[simp] theorem finite_word_C (a : F) (L : List F) :
    word (finiteResidue a) (L.map RatFunc.C) = cor (Arel F) L :=
  word_constants _ (finiteRing_C a) (finiteResidue_C a) L

@[simp] theorem infty_word_C (L : List F) :
    word (inftyResidue F) (L.map RatFunc.C) = cor (Arel F) L :=
  word_constants _ (inftyRing_C F) (inftyResidue_C F) L

end Spec

namespace Full
open Spec

def fullSpec (a : F) : V (Arel (RatFunc F)) →ₗ[ℚ] V (Arel F) :=
  (sp (finiteResidue a)).prodMap (logSpec a)

def fullSpecInfinity (F : Type*) [Field F] : V (Arel (RatFunc F)) →ₗ[ℚ] V (Arel F) :=
  (sp (inftyResidue F)).prodMap (logSpecInfinity F)

theorem fullSpec_cor (a : F) (L : List (RatFunc F)) :
    fullSpec a (fullCor (Arel (RatFunc F)) L) =
      (Spec.word (finiteResidue a) L,logSpec a (line L)) :=
  Prod.ext (sp_cor _ L) rfl

theorem fullSpecInfinity_cor (L : List (RatFunc F)) :
    fullSpecInfinity F (fullCor (Arel (RatFunc F)) L) =
      (Spec.word (inftyResidue F) L,logSpecInfinity F (line L)) :=
  Prod.ext (sp_cor _ L) rfl

theorem fullSpec_pair (a : F) (x y : RatFunc F) :
    fullSpec a (fullCor (Arel (RatFunc F)) [x,y]) = (0,log (leadingMap a (y-x))) := by
  rw [fullSpec_cor,word_low _ _ (by simp),logSpec_line]

theorem fullSpecInfinity_pair (x y : RatFunc F) :
    fullSpecInfinity F (fullCor (Arel (RatFunc F)) [x,y]) = (0,log (inftyLeading F (y-x))) := by
  rw [fullSpecInfinity_cor,word_low _ _ (by simp),line,logSpecInfinity_apply]

theorem fullSpec_normal (a : F) {L : List (RatFunc F)} {m t : RatFunc F}
    (hl : L.length ≠ 2) (h : Normal (finiteResidue a) L m t) :
    fullSpec a (fullCor (Arel (RatFunc F)) L) =
      fullCor (Arel F) (L.map fun x => res (finiteResidue a) (m*x+t)) := by
  rw [fullSpec_cor,word_normal _ h,reduced,line_ne L hl,map_zero,fullCor,
    line_ne _ (by simpa only [List.length_map] using hl)]

theorem fullSpecInfinity_normal {L : List (RatFunc F)} {m t : RatFunc F}
    (hl : L.length ≠ 2) (h : Normal (inftyResidue F) L m t) :
    fullSpecInfinity F (fullCor (Arel (RatFunc F)) L) =
      fullCor (Arel F) (L.map fun x => res (inftyResidue F) (m*x+t)) := by
  rw [fullSpecInfinity_cor,word_normal _ h,reduced,line_ne L hl,map_zero,fullCor,
    line_ne _ (by simpa only [List.length_map] using hl)]

private theorem line_constants (φ : RatFunc F →*₀ F) (h : ∀ x, φ (RatFunc.C x) = x)
    (L : List F) : logMap φ (line (L.map RatFunc.C)) = line L := by
  match L with
  | [x,y] => simp only [List.map_cons,List.map_nil,line,← map_sub,logMap_apply,h]
  | [] | [_] | _::_::_::_ => exact map_zero _

@[simp] theorem fullSpec_C (a : F) (L : List F) :
    fullSpec a (fullCor (Arel (RatFunc F)) (L.map RatFunc.C)) = fullCor (Arel F) L := by
  rw [fullSpec_cor,finite_word_C,logSpec,line_constants _ (leadingMap_C a)]
  rfl

@[simp] theorem fullSpecInfinity_C (L : List F) :
    fullSpecInfinity F (fullCor (Arel (RatFunc F)) (L.map RatFunc.C)) = fullCor (Arel F) L := by
  rw [fullSpecInfinity_cor,infty_word_C,logSpecInfinity,line_constants _ (inftyLeading_C F)]
  rfl

end Full
end GoncharovCut.Presentation
open GoncharovCut.Presentation.Full
#print axioms fullSpec_cor
#print axioms fullSpec_pair
#print axioms fullSpec_normal
#print axioms fullSpec_C
#print axioms fullSpecInfinity_pair
#print axioms fullSpecInfinity_normal
#print axioms fullSpecInfinity_C
