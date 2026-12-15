import GoncharovTriQuadBasic

/-!
# A scalar affine functional in weight three

The scalar expression on four vertices is cyclic, affine invariant and
zero on sparse words. Extending it by zero in all other weights therefore
gives a linear functional on the affine quotient before specialization.
-/
noncomputable section
open scoped Classical
open GoncharovCut GoncharovCut.Presentation GoncharovCut.Presentation.Spec
namespace GoncharovBW
set_option maxHeartbeats 3600000
set_option synthInstance.maxHeartbeats 360000
set_option maxRecDepth 3600

variable {F : Type} [Field F] (P : F → ℝ) (h0 : P 0 = 0) (hi : ∀ x : F, P x⁻¹ = P x)

def quadWord : List F → ℝ
  | [a,b,c,d] => quad P a b c d
  | _ => 0

theorem quadWord_other (L : List F) (hl : L.length ≠ 4) : quadWord P L = 0 := by
  match L with
  | [a,b,c,d] => simp at hl
  | [] | [_] | [_,_] | [_,_,_] | _::_::_::_::_::_ => rfl

include hi in
private theorem quadWord_step (L : List F) : quadWord P (L.rotate 1) = quadWord P L := by
  by_cases hl : L.length = 4
  · match L with
    | [a,b,c,d] =>
      rw [List.rotate_cons_succ,List.rotate_zero]
      exact quad_rotate P hi a b c d
    | [] | [_] | [_,_] | [_,_,_] | _::_::_::_::_::_ => simp at hl
  rw [quadWord_other _ _ (by rwa [List.length_rotate]),quadWord_other _ L hl]

include hi in
private theorem quadWord_rotate (L : List F) (j : ℕ) :
    quadWord P (L.rotate j) = quadWord P L := by
  induction j with
  | zero => rw [List.rotate_zero]
  | succ j ih => rw [← List.rotate_rotate,quadWord_step P hi,ih]

private theorem quadWord_scale (t : Fˣ) (L : List F) :
    quadWord P (L.map fun x => (t:F)*x) = quadWord P L := by
  match L with
  | [a,b,c,d] =>
    simpa only [List.map_cons,List.map_nil,quadWord,add_zero] using
      quad_map P t 0 t.ne_zero a b c d
  | [] | [_] | [_,_] | [_,_,_] | _::_::_::_::_::_ => rfl

private theorem quadWord_shift (t : F) (L : List F) :
    quadWord P (L.map fun x => x+t) = quadWord P L := by
  match L with
  | [a,b,c,d] =>
    simpa only [List.map_cons,List.map_nil,quadWord,one_mul] using
      quad_map P 1 t one_ne_zero a b c d
  | [] | [_] | [_,_] | [_,_,_] | _::_::_::_::_::_ => rfl

include h0 hi in
private theorem quadWord_sparse (e : ℕ → Fˣ) (L : List Vertex) (hl : nz L < 2) :
    quadWord P (readList e L) = 0 := by
  have h₁ (x : F) : quad P x 0 0 0 = 0 :=
    (quad_rotate P hi x 0 0 0).symm.trans (quad_sparse P h0 x)
  have h₂ (x : F) : quad P 0 x 0 0 = 0 :=
    (quad_rotate P hi 0 x 0 0).symm.trans (h₁ x)
  have h₃ (x : F) : quad P 0 0 x 0 = 0 :=
    (quad_rotate P hi 0 0 x 0).symm.trans (h₂ x)
  match L with
  | [a,b,c,d] =>
    cases a <;> cases b <;> cases c <;> cases d <;>
      simp [nz,readList,label,quadWord,h₁,h₂,h₃,quad_sparse P h0] at hl ⊢
  | [] | [_] | [_,_] | [_,_,_] | _::_::_::_::_::_ => rfl

include h0 hi in
theorem quadWord_ker : Arel F ≤ LinearMap.ker (Finsupp.linearCombination ℚ (quadWord P)) := by
  have he (L : List F) : Finsupp.linearCombination ℚ (quadWord P) (symbol L) = quadWord P L := by
    rw [symbol,Finsupp.linearCombination_single,one_smul]
  refine sup_le (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
  · intro x hx
    change Finsupp.linearCombination ℚ (quadWord P) x = 0
    change Rel F x at hx
    cases hx with
    | cyclic L j => rw [map_sub,he,he,quadWord_rotate P hi,sub_self]
    | scale t L _ => rw [map_sub,he,he,quadWord_scale,sub_self]
    | sparse e L hl => rw [he,quadWord_sparse P h0 hi _ _ hl]
  · intro x hx
    change Finsupp.linearCombination ℚ (quadWord P) x = 0
    change AffineRel F x at hx
    cases hx with
    | low L hl => rw [he,quadWord_other P L (by omega)]
    | shift t L => rw [map_sub,he,he,quadWord_shift,sub_self]

def affineT : A F →ₗ[ℚ] ℝ :=
  (Arel F).liftQ (Finsupp.linearCombination ℚ (quadWord P)) (quadWord_ker P h0 hi)

theorem affineT_list (L : List F) : affineT P h0 hi (cor (Arel F) L) = quadWord P L := by
  rw [affineT,cor,Submodule.mkQ_apply,Submodule.liftQ_apply,symbol,
    Finsupp.linearCombination_single,one_smul]

theorem affineT_cor (a b c d : F) :
    affineT P h0 hi (cor (Arel F) [a,b,c,d]) = quad P a b c d :=
  affineT_list P h0 hi _

theorem affineT_other (n : ℕ) (hn : n ≠ 3) (x : A F) (hx : x ∈ (affine F).weights n) :
    affineT P h0 hi x = 0 := by
  suffices (affine F).weights n ≤ LinearMap.ker (affineT P h0 hi) from this hx
  apply Submodule.span_le.mpr
  rintro _ ⟨e,L,hl,rfl⟩
  change affineT P h0 hi (cor (Arel F) (readList e L)) = 0
  rw [affineT_list,quadWord_other _ _ (by rw [readList,List.length_map,hl]; omega)]

variable (K : Type) [Field K]

theorem weight_three_span :
    (affine K).weights 3 = Submodule.span ℚ (Set.range fun t : K × K × K × K =>
      cor (Arel K) [t.1,t.2.1,t.2.2.1,t.2.2.2]) := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨e,L,hl,rfl⟩
    match L with
    | [a,b,c,d] =>
      apply Submodule.subset_span
      exact ⟨(label e a,label e b,label e c,label e d),rfl⟩
    | [] | [_] | [_,_] | [_,_,_] | _::_::_::_::_::_ => simp at hl
  · apply Submodule.span_le.mpr
    rintro _ ⟨⟨a,b,c,d⟩,rfl⟩
    exact (affine K).cor_mem_weights (L := [a,b,c,d]) rfl

theorem weight_three_sum (x : A K) (hx : x ∈ (affine K).weights 3) :
    ∃ c : (K × K × K × K) →₀ ℚ,
      ∑ t ∈ c.support, c t • cor (Arel K) [t.1,t.2.1,t.2.2.1,t.2.2.2] = x := by
  rw [weight_three_span] at hx
  exact Finsupp.mem_span_range_iff_exists_finsupp.mp hx

end GoncharovBW
open GoncharovBW
#print axioms affineT
#print axioms affineT_cor
#print axioms affineT_other
#print axioms weight_three_span
#print axioms weight_three_sum
