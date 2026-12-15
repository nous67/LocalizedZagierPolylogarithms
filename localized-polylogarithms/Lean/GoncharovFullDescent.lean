import GoncharovFullScale

/-!
# Descent of the full cyclic cut

In degree one the cut vanishes. The full cut on higher symbols descends
through the affine presentation. Projection away from the logarithmic
coordinate gives exactly the truncated cut already used in the depth proof.
-/
noncomputable section
open Finset
open scoped TensorProduct Classical
namespace GoncharovCut.Presentation.Full
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 260000

variable {F : Type*} [Field F] (W : Submodule ℚ (Free F)) (ha : Arel F ≤ W)

theorem cut_read (e : ℕ → Fˣ) (L : List Vertex) :
    cut W (readList e L) =
      ∑ j ∈ range L.length, ∑ a ∈ Icc 1 (L.length-2),
        wedge (fullCor W (readList e (left L j a))) (fullCor W (readList e (right L j a))) := by
  simp only [cut_eq,readList,List.length_map,first_map,second_map,left,right]

theorem nz_le (L : List Vertex) (j a : ℕ) :
    nz (left L j a) ≤ nz L ∧ nz (right L j a) ≤ nz L := by
  have h := nz_cut L j a
  have hleft := nz_append ((L.rotate j).take (a+1)) ((L.rotate j).drop (a+1))
  rw [List.take_append_drop] at hleft
  have hrot : nz (L.rotate j) = nz L := ((L.rotate_perm j).filter Option.isSome).length_eq
  rw [hrot] at hleft
  have hsub := nz_append (((L.rotate j).take (a+1)).take 1) (((L.rotate j).take (a+1)).drop 1)
  rw [List.take_append_drop,List.take_take,Nat.min_eq_left (by omega)] at hsub
  unfold left at *
  omega

include ha in
theorem sparse_high (e : ℕ → Fˣ) (L : List Vertex) (hl : 3 ≤ L.length) (hs : nz L < 2) :
    fullCor W (readList e L) = 0 := by
  rw [fullCor,sparse W ((basic_le_Arel F).trans ha) e L hs,
    line_ne _ (by rw [readList,List.length_map]; omega)]
  rfl

include ha in
theorem cut_sparse (e : ℕ → Fˣ) (L : List Vertex) (h : nz L < 2) :
    cut W (readList e L) = 0 := by
  by_cases hl : L.length ≤ 2
  · exact cut_low W _ (by rwa [readList,List.length_map])
  by_cases hl' : 4 ≤ L.length
  · rw [cut_read]
    refine sum_eq_zero fun j _ => sum_eq_zero fun a hₐ => ?_
    obtain ⟨hlft,hrgt⟩ := nz_le L j a
    obtain ⟨h₁,h₂⟩ := mem_Icc.mp hₐ
    by_cases h' : 2 ≤ a
    · have he : 3 ≤ (left L j a).length := by rw [left,List.length_take,List.length_rotate]; omega
      rw [sparse_high W ha e _ he (by omega)]
      simp [wedge]
    · have he : 3 ≤ (right L j a).length := by
        rw [right,List.length_append,List.length_take,List.length_drop,List.length_rotate]
        omega
      rw [sparse_high W ha e _ he (by omega)]
      simp [wedge]
  match L with
  | [x,y,z] =>
    change cut W [label e x,label e y,label e z] = 0
    apply triangle_repeat W ha
    cases x <;> cases y <;> cases z <;> simp [nz] at h <;> simp
  | [] | [_] | [_,_] | _::_::_::_::_ => simp only [List.length_cons,List.length_nil] at *; omega

def cutLinear : Free F →ₗ[ℚ] Square W := Finsupp.linearCombination ℚ (cut W)

@[simp] theorem cut_symbol (L : List F) : cutLinear W (symbol L) = cut W L := by
  rw [cutLinear,symbol,Finsupp.linearCombination_single,one_smul]

include ha in
theorem Arel_le_ker : Arel F ≤ LinearMap.ker (cutLinear W) := by
  refine sup_le (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
  · intro x hx
    change cutLinear W x = 0
    change Rel F x at hx
    cases hx with
    | cyclic L j => rw [map_sub,cut_symbol,cut_symbol,cut_rotate,sub_self]
    | scale c L hl => rw [map_sub,cut_symbol,cut_symbol,cut_scale W ha,sub_self]
    | sparse e L h => rw [cut_symbol,cut_sparse W ha e L h]
  · intro x hx
    change cutLinear W x = 0
    change AffineRel F x at hx
    cases hx with
    | low L hl => rw [cut_symbol,cut_low W L hl]
    | shift b L => rw [map_sub,cut_symbol,cut_symbol,cut_translate W ha b L,sub_self]

def Compatible : Prop := W ≤ LinearMap.ker (cutLinear W)

theorem compatible_extra (S : Set (Free F)) :
    Compatible (Aextra S) ↔ ∀ x ∈ S, cutLinear (Aextra S) x = 0 := by
  constructor
  · intro hc x hx
    exact hc ((show Submodule.span ℚ S ≤ Aextra S from le_sup_right) (Submodule.subset_span hx))
  · exact fun h => sup_le (Arel_le_ker _ (Arel_le_extra S)) (Submodule.span_le.mpr h)

def descend (hc : Compatible W) : Space W →ₗ[ℚ] Square W :=
  W.liftQ (cutLinear W) hc

@[simp] theorem descend_cor (hc : Compatible W) (L : List F) :
    descend W hc (cor W L) = cut W L := by
  rw [descend,cor,Submodule.mkQ_apply,Submodule.liftQ_apply,cut_symbol]

include ha in
theorem project_cut (L : List F) :
    TensorProduct.map (LinearMap.fst ℚ (Space W) (G F)) (LinearMap.fst ℚ (Space W) (G F))
      (cut W L) = Presentation.cut W L := by
  simp only [cut_eq,map_sum,Presentation.cut,wedge,Presentation.term,map_sub,
    TensorProduct.map_tmul,LinearMap.fst_apply,fullCor]
  refine sum_congr rfl fun j _ => ?_
  symm
  apply sum_subset
  · intro a h
    rw [mem_Icc] at *
    omega
  · intro a had hn
    rw [mem_Icc] at had hn
    by_cases h : a = 1
    · rw [low W ha (first L j a) (by rw [first,List.length_take]; omega)]
      simp
    · rw [low W ha (second L j a) (by
        rw [second,List.length_append,List.length_take,List.length_drop,List.length_rotate]
        omega)]
      simp

include ha in
theorem compatible_truncated (hc : Compatible W) : Presentation.Compatible W := by
  let P := TensorProduct.map (LinearMap.fst ℚ (Space W) (G F)) (LinearMap.fst ℚ (Space W) (G F))
  have he : Presentation.cutLinear W = P.comp (cutLinear W) := by
    apply free_ext
    intro L
    rw [LinearMap.comp_apply,cut_symbol,Presentation.cut_symbol]
    exact (project_cut W ha L).symm
  intro x hx
  change Presentation.cutLinear W x = 0
  have h0 : cutLinear W x = 0 := hc hx
  rw [he,LinearMap.comp_apply,h0,map_zero]

section
variable (F : Type*) [Field F]

def d : Space (Arel F) →ₗ[ℚ] Square (Arel F) :=
  descend (Arel F) (Arel_le_ker (Arel F) le_rfl)

def delta : V (Arel F) →ₗ[ℚ] Square (Arel F) :=
  (d F).comp (LinearMap.fst ℚ _ _)

@[simp] theorem d_cor (L : List F) :
    d F (cor (Arel F) L) = cut (Arel F) L :=
  descend_cor _ _ L

@[simp] theorem delta_fullCor (L : List F) :
    delta F (fullCor (Arel F) L) = cut (Arel F) L :=
  d_cor F L

@[simp] theorem delta_log (g : G F) : delta F (0,g) = 0 :=
  map_zero (d F)

theorem project_d (x : Space (Arel F)) :
    TensorProduct.map (LinearMap.fst ℚ (Space (Arel F)) (G F))
      (LinearMap.fst ℚ (Space (Arel F)) (G F)) (d F x) = (affine F).d x := by
  let P := TensorProduct.map (LinearMap.fst ℚ (Space (Arel F)) (G F))
    (LinearMap.fst ℚ (Space (Arel F)) (G F))
  have he : P.comp (d F) = (affine F).d := by
    apply quotient_ext
    intro L
    rw [LinearMap.comp_apply,d_cor]
    exact (project_cut _ le_rfl L).trans (Presentation.descend_cor _ (compatible_Arel F) L).symm
  exact LinearMap.congr_fun he x

end
end GoncharovCut.Presentation.Full
#print axioms GoncharovCut.Presentation.Full.Arel_le_ker
#print axioms GoncharovCut.Presentation.Full.compatible_extra
#print axioms GoncharovCut.Presentation.Full.compatible_truncated
#print axioms GoncharovCut.Presentation.Full.d_cor
#print axioms GoncharovCut.Presentation.Full.delta_fullCor
#print axioms GoncharovCut.Presentation.Full.project_d
