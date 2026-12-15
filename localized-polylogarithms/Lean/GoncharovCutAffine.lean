import GoncharovCutPresentationGrading
import GoncharovCyclicCancel

/-!
# The affine presentation before specialization, modulo weight one

We kill all words of length at most two and impose simultaneous translation
in addition to cyclicity, scaling and the sparse relations. The projected
cut already annihilates these relations. Further homogeneous relations can
be added by checking their projected cuts in the final quotient.
-/
noncomputable section
open Finset
namespace GoncharovCut.Presentation

variable {F : Type*} [Field F]

inductive AffineRel (F : Type*) [Field F] : Free F → Prop where
  | low (L : List F) (hl : L.length ≤ 2) : AffineRel F (symbol L)
  | shift (t : F) (L : List F) :
      AffineRel F (symbol (L.map (fun x => x+t)) - symbol L)

def Arel (F : Type*) [Field F] : Submodule ℚ (Free F) :=
  basic F ⊔ Submodule.span ℚ {x | AffineRel F x}

theorem basic_le_Arel (F : Type*) [Field F] : basic F ≤ Arel F := le_sup_left

variable (W : Submodule ℚ (Free F)) (ha : Arel F ≤ W)

include ha in
theorem affine_rel_zero {x : Free F} (h : AffineRel F x) : W.mkQ x = 0 := by
  rw [Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
  exact ha ((show Submodule.span ℚ {y | AffineRel F y} ≤ Arel F from le_sup_right) (Submodule.subset_span h))

theorem low (ha : Arel F ≤ W) (L : List F) (hl : L.length ≤ 2) : cor W L = 0 :=
  affine_rel_zero W ha (.low L hl)

theorem translate (ha : Arel F ≤ W) (t : F) (L : List F) :
    cor W (L.map (fun x => x+t)) = cor W L := by
  apply sub_eq_zero.mp
  rw [cor,cor,← map_sub]
  exact affine_rel_zero W ha (.shift t L)

theorem affine_invariant (ha : Arel F ≤ W) (c : Fˣ) (t : F) (L : List F) :
    cor W (L.map (fun x => (c:F) * x + t)) = cor W L := by
  by_cases hL : 3 ≤ L.length
  · rw [← scale W ((basic_le_Arel F).trans ha) c L hL]
    exact (show cor W (L.map (fun x => (c:F) * x + t)) =
        cor W (L.map (fun x => (c:F) * x)) by
      simpa only [List.map_map,Function.comp_def] using
        translate W ha t (L.map (fun x => (c:F) * x)))
  · rw [low W ha _ (by rw [List.length_map]; omega),low W ha L (by omega)]

omit [Field F] in
theorem cut_low (L : List F) (hL : L.length ≤ 2) : cut W L = 0 := by
  apply sum_eq_zero
  intro j _
  apply sum_eq_zero
  intro a ha
  obtain ⟨h₁,h₂⟩ := mem_Icc.mp ha
  omega

theorem cut_translate (ha : Arel F ≤ W) (t : F) (L : List F) :
    cut W (L.map (fun x => x+t)) = cut W L := by
  rw [cut,cut,List.length_map]
  refine sum_congr rfl fun j _ => sum_congr rfl fun a _ => ?_
  rw [term,first_map,second_map,translate W ha t,translate W ha t]
  rfl

theorem Arel_le_ker (ha : Arel F ≤ W) : Arel F ≤ LinearMap.ker (cutLinear W) := by
  refine sup_le (basic_le_ker W ((basic_le_Arel F).trans ha)) (Submodule.span_le.mpr ?_)
  intro x hx
  change cutLinear W x = 0
  change AffineRel F x at hx
  cases hx with
  | low L hl => rw [cut_symbol,cut_low W L hl]
  | shift t L => rw [map_sub,cut_symbol,cut_symbol,cut_translate W ha t,sub_self]

theorem compatible_Arel (F : Type*) [Field F] : Compatible (Arel F) :=
  Arel_le_ker _ le_rfl

theorem homogeneous_Arel (F : Type*) [Field F] : Homogeneous (Arel F) := by
  refine homogeneous_sup _ _ (homogeneous_basic F) (homogeneous_span _ ?_)
  intro x hx m
  change AffineRel F x at hx
  cases hx with
  | low L hl =>
    rw [component_symbol]
    split <;> simp
  | shift t L =>
    rw [map_sub,component_symbol,component_symbol,List.length_map]
    split <;> simp

def affine (F : Type*) [Field F] : Coalgebra F (Space (Arel F)) :=
  coalgebra _ (basic_le_Arel F) (compatible_Arel F)

theorem affine_indep (F : Type*) [Field F] : iSupIndep (affine F).weights :=
  weights_indep _ (basic_le_Arel F) (compatible_Arel F) (homogeneous_Arel F)

theorem affine_top (F : Type*) [Field F] : (⨆ m, (affine F).weights m) = ⊤ :=
  weights_top _ (basic_le_Arel F) (compatible_Arel F)

theorem affine_anti (F : Type*) [Field F] : (affine F).Anti :=
  dualBracket_antisymm _ (basic_le_Arel F) (compatible_Arel F)

theorem affine_jacobi (F : Type*) [Field F] : (affine F).Jacobi :=
  jacobi _ (basic_le_Arel F) (compatible_Arel F)

theorem low_weights (ha : Arel F ≤ W) (hc : Compatible W) (m : ℕ) (hm : m ≤ 1) :
    (coalgebra W ((basic_le_Arel F).trans ha) hc).weights m = ⊥ := by
  apply bot_unique
  apply Submodule.span_le.mpr
  rintro _ ⟨e,L,hL,rfl⟩
  change cor W (readList e L) = 0
  exact low W ha _ (by rw [readList,List.length_map]; omega)

theorem affine_low (F : Type*) [Field F] (m : ℕ) (hm : m ≤ 1) : (affine F).weights m = ⊥ :=
  low_weights _ le_rfl (compatible_Arel F) m hm

section Extra

variable (S : Set (Free F))

abbrev Aextra := Arel F ⊔ Submodule.span ℚ S

theorem Arel_le_extra : Arel F ≤ Aextra S := le_sup_left

theorem compatible_Aextra :
    Compatible (Aextra S) ↔ ∀ x ∈ S, cutLinear (Aextra S) x = 0 := by
  constructor
  · intro hc x hx
    exact hc ((show Submodule.span ℚ S ≤ Aextra S from le_sup_right) (Submodule.subset_span hx))
  · exact fun h => sup_le (Arel_le_ker _ (Arel_le_extra S)) (Submodule.span_le.mpr h)

variable (h : ∀ x ∈ S, cutLinear (Aextra S) x = 0)
    (hg : ∀ x ∈ S, ∀ m, component m x = x ∨ component m x = 0)

include hg in
theorem homogeneous_Aextra : Homogeneous (Aextra S) :=
  homogeneous_sup _ _ (homogeneous_Arel F) (homogeneous_span S hg)

def affineExtra : Coalgebra F (Space (Aextra S)) :=
  coalgebra _ ((basic_le_Arel F).trans (Arel_le_extra S)) ((compatible_Aextra S).mpr h)

include hg in
theorem affineExtra_indep : iSupIndep (affineExtra S h).weights :=
  weights_indep _ ((basic_le_Arel F).trans (Arel_le_extra S))
    ((compatible_Aextra S).mpr h) (homogeneous_Aextra S hg)

theorem affineExtra_anti : (affineExtra S h).Anti :=
  dualBracket_antisymm _ ((basic_le_Arel F).trans (Arel_le_extra S)) ((compatible_Aextra S).mpr h)

theorem affineExtra_jacobi : (affineExtra S h).Jacobi :=
  jacobi _ ((basic_le_Arel F).trans (Arel_le_extra S)) ((compatible_Aextra S).mpr h)

end Extra
end GoncharovCut.Presentation
#print axioms GoncharovCut.Presentation.affine_invariant
#print axioms GoncharovCut.Presentation.Arel_le_ker
#print axioms GoncharovCut.Presentation.compatible_Arel
#print axioms GoncharovCut.Presentation.homogeneous_Arel
#print axioms GoncharovCut.Presentation.affine_indep
#print axioms GoncharovCut.Presentation.affine_top
#print axioms GoncharovCut.Presentation.affine_low
#print axioms GoncharovCut.Presentation.affine_anti
#print axioms GoncharovCut.Presentation.affine_jacobi
#print axioms GoncharovCut.Presentation.compatible_Aextra
#print axioms GoncharovCut.Presentation.homogeneous_Aextra
#print axioms GoncharovCut.Presentation.affineExtra_indep
#print axioms GoncharovCut.Presentation.affineExtra_anti
#print axioms GoncharovCut.Presentation.affineExtra_jacobi
