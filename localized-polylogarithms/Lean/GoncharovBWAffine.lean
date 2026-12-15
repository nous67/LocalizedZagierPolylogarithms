import GoncharovSpecRelations
import ZagierGlobalValues

/-!
# A scalar dilogarithm on the affine presentation

The raw functional is zero outside triangles. The even-weight inversion
identity and reflection ensure cyclicity, including coincident vertices.
No specialization relations are used here. The spanning result at the end
also applies over a rational function field.
-/
noncomputable section
open scoped Classical
open GoncharovCut GoncharovCut.Presentation GoncharovCut.Presentation.Spec ZagierIntegral
namespace GoncharovBW
set_option maxHeartbeats 3400000
set_option synthInstance.maxHeartbeats 360000
set_option maxRecDepth 3600

variable {F : Type*} [Field F] (σ : F →+* ℂ)
    (h : ∀ z : ℂ, globalPeriod 2 (1-z) = -globalPeriod 2 z)

private theorem period_inv (z : ℂ) :
    globalPeriod 2 z⁻¹ = -globalPeriod 2 z := by
  norm_num [globalPeriod_inv]

private theorem period_zero : globalPeriod 2 0 = 0 := by
  have hi := period_inv 0
  rw [inv_zero] at hi
  linarith

include h in
private theorem period_one : globalPeriod 2 1 = 0 := by
  simpa [period_zero] using h 0

def triValue : List F → ℝ
  | [a,b,c] => -globalPeriod 2 (σ ((c-b)/(a-b)))
  | _ => 0

private theorem tri_other (L : List F) (hl : L.length ≠ 3) : triValue σ L = 0 := by
  match L with
  | [a,b,c] => simp at hl
  | [] | [_] | [_,_] | _::_::_::_::_ => rfl

include h in
private theorem tri_step (a b c : F) :
    triValue σ [b,c,a] = triValue σ [a,b,c] := by
  rw [triValue,triValue]
  by_cases he : c = b
  · subst c
    simp
  have e : (a-c)/(b-c) = 1 - ((c-b)/(a-b))⁻¹ := by
    rw [inv_div]
    have he₁ := sub_ne_zero.mpr he
    have he₂ := sub_ne_zero.mpr (Ne.symm he)
    field_simp
    ring
  rw [e,map_sub,map_one,map_inv₀,h,period_inv,neg_neg]

include h in
private theorem tri_rotate_one (L : List F) : triValue σ (L.rotate 1) = triValue σ L := by
  by_cases hl : L.length = 3
  · match L with
    | [a,b,c] =>
      rw [List.rotate_cons_succ,List.rotate_zero]
      exact tri_step σ h a b c
    | [] | [_] | [_,_] | _::_::_::_::_ => simp at hl
  rw [tri_other _ _ (by rwa [List.length_rotate]),tri_other _ L hl]

include h in
private theorem tri_rotate (L : List F) (j : ℕ) :
    triValue σ (L.rotate j) = triValue σ L := by
  induction j with
  | zero => rw [List.rotate_zero]
  | succ j ih => rw [← List.rotate_rotate,tri_rotate_one σ h,ih]

private theorem tri_scale (t : Fˣ) (L : List F) :
    triValue σ (L.map fun x => (t:F)*x) = triValue σ L := by
  match L with
  | [a,b,c] =>
    simp only [List.map_cons,List.map_nil,triValue,← mul_sub,mul_div_mul_left _ _ t.ne_zero]
  | [] | [_] | [_,_] | _::_::_::_::_ => rfl

private theorem tri_shift (t : F) (L : List F) :
    triValue σ (L.map fun x => x+t) = triValue σ L := by
  match L with
  | [a,b,c] => simp [triValue]
  | [] | [_] | [_,_] | _::_::_::_::_ => rfl

include h in
private theorem tri_sparse (e : ℕ → Fˣ) (L : List Vertex) (hl : nz L < 2) :
    triValue σ (readList e L) = 0 := by
  match L with
  | [a,b,c] =>
    cases a <;> cases b <;> cases c <;>
      simp [nz,readList,label,triValue,period_zero,period_one h] at hl ⊢
  | [] | [_] | [_,_] | _::_::_::_::_ => rfl

include h in
theorem tri_ker : Arel F ≤ LinearMap.ker (Finsupp.linearCombination ℚ (triValue σ)) := by
  have he (L : List F) : Finsupp.linearCombination ℚ (triValue σ) (symbol L) = triValue σ L := by
    rw [symbol,Finsupp.linearCombination_single,one_smul]
  refine sup_le (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
  · intro x hx
    change Finsupp.linearCombination ℚ (triValue σ) x = 0
    change Rel F x at hx
    cases hx with
    | cyclic L j => rw [map_sub,he,he,tri_rotate σ h,sub_self]
    | scale t L _ => rw [map_sub,he,he,tri_scale,sub_self]
    | sparse e L hl => rw [he,tri_sparse σ h _ _ hl]
  · intro x hx
    change Finsupp.linearCombination ℚ (triValue σ) x = 0
    change AffineRel F x at hx
    cases hx with
    | low L hl => rw [he,tri_other σ L (by omega)]
    | shift t L => rw [map_sub,he,he,tri_shift,sub_self]

def affineD : A F →ₗ[ℚ] ℝ :=
  (Arel F).liftQ (Finsupp.linearCombination ℚ (triValue σ)) (tri_ker σ h)

theorem affineD_list (L : List F) : affineD σ h (cor (Arel F) L) = triValue σ L := by
  rw [affineD,cor,Submodule.mkQ_apply,Submodule.liftQ_apply,symbol,
    Finsupp.linearCombination_single,one_smul]

theorem affineD_cor (a b c : F) :
    affineD σ h (cor (Arel F) [a,b,c]) = -globalPeriod 2 (σ ((c-b)/(a-b))) :=
  affineD_list σ h _

theorem affineD_poly (x : F) :
    affineD σ h ((affine F).poly 2 x) = globalPeriod 2 (σ x) := by
  change affineD σ h (-cor (Arel F) [1,0,x]) = _
  rw [map_neg,affineD_cor,neg_neg,sub_zero,sub_zero,div_one]

theorem affineD_other (n : ℕ) (hn : n ≠ 2) (x : A F) (hx : x ∈ (affine F).weights n) :
    affineD σ h x = 0 := by
  suffices (affine F).weights n ≤ LinearMap.ker (affineD σ h) from this hx
  apply Submodule.span_le.mpr
  rintro _ ⟨e,L,hl,rfl⟩
  change affineD σ h (cor (Arel F) (readList e L)) = 0
  rw [affineD_list,tri_other _ _ (by rw [readList,List.length_map,hl]; omega)]

theorem affine_triangle (a b c : F) :
    cor (Arel F) [a,b,c] = -(affine F).poly 2 ((c-b)/(a-b)) := by
  change cor (Arel F) [a,b,c] = - -cor (Arel F) [1,0,(c-b)/(a-b)]
  rw [neg_neg,← translate (Arel F) le_rfl (-b) [a,b,c]]
  simp only [List.map_cons,List.map_nil,← sub_eq_add_neg,sub_self]
  by_cases ha : a-b = 0
  · rw [ha,div_zero]
    have hs := sparse_map (fun z : F => z*(c-b)) (fun _ => (1:Fˣ))
      [none,none,some 0] (by decide)
    have h₀ : cor (Arel F) [1,0,0] = 0 :=
      sparse _ (basic_le_Arel F) (fun _ => 1) [some 0,none,none] (by decide)
    rw [h₀]
    simpa [readList,label] using hs
  let u := Units.mk0 (a-b)⁻¹ (inv_ne_zero ha)
  rw [← scale (Arel F) (basic_le_Arel F) u [a-b,0,c-b] (by simp)]
  simp only [List.map_cons,List.map_nil,show (u : F) = (a-b)⁻¹ from rfl,
    mul_zero,inv_mul_cancel₀ ha,div_eq_inv_mul]

variable (K : Type*) [Field K]

theorem weight_two_span :
    (affine K).weights 2 = Submodule.span ℚ (Set.range ((affine K).poly 2)) := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨e,L,hl,rfl⟩
    match L with
    | [a,b,c] =>
      change cor (Arel K) [label e a,label e b,label e c] ∈ _
      rw [affine_triangle]
      exact Submodule.neg_mem _ (Submodule.subset_span (Set.mem_range_self _))
    | [] | [_] | [_,_] | _::_::_::_::_ => simp at hl
  · apply Submodule.span_le.mpr
    rintro _ ⟨x,rfl⟩
    exact (affine K).poly_mem_weights 2 x (by decide)

theorem weight_two_sum (x : A K) (hx : x ∈ (affine K).weights 2) :
    ∃ c : K →₀ ℚ, ∑ t ∈ c.support, c t • (affine K).poly 2 t = x := by
  rw [weight_two_span] at hx
  exact Finsupp.mem_span_range_iff_exists_finsupp.mp hx

end GoncharovBW
open GoncharovBW
#print axioms affineD
#print axioms affineD_poly
#print axioms affineD_other
#print axioms affine_triangle
#print axioms weight_two_span
#print axioms weight_two_sum
