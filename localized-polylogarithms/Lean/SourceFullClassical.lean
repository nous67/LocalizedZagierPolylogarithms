import SourceSpanning

/-!
# CMRR Conjecture 42 on the full graded space

Conjecture 42 uses the full homogeneous component as domain, followed
by the truncated cobracket. Conjecture 44 uses the quotient by weight
one. Here the full classical symbol is the negative of the integral
in CMRR Definition 16 and (23), including for n = 1.
-/
noncomputable section
open scoped Classical TensorProduct
open NumberField PeriodCriterion BBDR.Published
open GoncharovCut GoncharovCut.Presentation GoncharovCut.Presentation.Spec
open GoncharovCut.Presentation.SourceAffine
open NumberFieldReview
namespace NumberFieldAudit

set_option maxHeartbeats 4600000
set_option synthInstance.maxHeartbeats 350000
set_option synthInstance.maxSize 950
set_option maxRecDepth 4100

variable (F : Type) [Field F]

def fullWeight (n : ℕ) : Submodule ℚ (Native F) :=
  if n = 1 then LinearMap.range (inOne F) else LinearMap.range (inWeight F n)

def fullLi (n : ℕ) (a : Fˣ) : Native F :=
  let M : List F := 1 :: List.replicate (n-1) 0;
  -(word F (M ++ [a.val]) - word F (0 :: M))

variable [Infinite F]

theorem fullLi_one (a : Fˣ) :
    toFull F (fullLi F 1 a) = (0, -Full.log (1-a.val)) := by
  change toFull F (-(word F [1,a.val] - word F [0,1])) = _
  rw [map_neg,map_sub,toFull_word,toFull_word,Full.fullCor_pair _ (Arel_le_W F),
    Full.fullCor_pair _ (Arel_le_W F),sub_zero,Full.log_one,Full.log_symm]
  simp

/-- Weight-one spanning is elementary and uses no arithmetic assumptions. -/
theorem one_span (x : Full.G F) :
    ((0 : Space (W F)), x) ∈ Submodule.span ℚ (Set.range (fun a : Fˣ =>
      toFull F (fullLi F 1 a))) := by
  let S := Submodule.span ℚ (Set.range (fun a : Fˣ => toFull F (fullLi F 1 a)))
  have hunit (u : Fˣ) : ((0 : Space (W F)),Full.log (u:F)) ∈ S := by
    by_cases he : (u:F) = 1
    · rw [he,Full.log_one]
      exact Submodule.zero_mem _
    let a := Units.mk0 (1 - (u:F)) (sub_ne_zero.mpr (Ne.symm he))
    have h : toFull F (fullLi F 1 a) ∈ S := Submodule.subset_span ⟨a,rfl⟩
    rw [fullLi_one,show 1 - (a:F) = (u:F) from sub_sub_cancel _ _] at h
    simpa only [Prod.neg_mk,neg_zero,neg_neg] using S.neg_mem h
  induction x using TensorProduct.induction_on with
  | zero => exact Submodule.zero_mem _
  | add x y hx hy =>
    simpa only [Prod.mk_add_mk,zero_add] using S.add_mem hx hy
  | tmul q u =>
    have hu := S.smul_mem q (hunit u.toMul)
    rw [Full.log_unit,Prod.smul_mk,smul_zero,TensorProduct.smul_tmul',smul_eq_mul,mul_one] at hu
    exact hu

theorem one_whole (x : Native F) (hx : x ∈ fullWeight F 1) :
    x ∈ Submodule.span ℚ (Set.range (fullLi F 1)) ∧ (toFull F x).1 = 0 := by
  rw [fullWeight,if_pos rfl] at hx
  obtain ⟨q,rfl⟩ := hx
  refine ⟨?_,by rw [toFull_inOne]⟩
  have h : (toFull F) (inOne F q) ∈
      (Submodule.span ℚ (Set.range (fullLi F 1))).map (toFull F).toLinearMap := by
    rw [toFull_inOne,Submodule.map_span,← Set.range_comp]
    exact one_span F (One.equivalence F q)
  obtain ⟨x,hx,he⟩ := h
  exact (toFull F).injective he ▸ hx


end NumberFieldAudit
namespace NumberFieldAudit
variable (F : Type) [Field F] [NumberField F]

theorem fullLi_high (n : ℕ) (hn : 2 ≤ n) (a : Fˣ) :
    toFull F (fullLi F n a) =
      (-projectedIntegral F (1 :: List.replicate (n-1) 0) a.val,0) := by
  let M : List F := 1 :: List.replicate (n-1) 0
  have hM : M.length = n := by simp [M]; omega
  change toFull F (-(word F (M ++ [a.val]) - word F (0 :: M))) = _
  have e₁ : (M ++ [a.val]).length ≠ 2 := by rw [List.length_append,hM]; simp; omega
  have e₂ : (0 :: M).length ≠ 2 := by rw [List.length_cons,hM]; omega
  rw [map_neg,map_sub,toFull_word,toFull_word,Full.fullCor,Full.fullCor,
    Full.line_ne _ e₁, Full.line_ne _ e₂]
  exact Prod.ext rfl (by simp)

theorem span_iff_image {X Y : Type} [AddCommGroup X] [Module ℚ X]
    [AddCommGroup Y] [Module ℚ Y] {ι : Type} (f : X →ₗ[ℚ] Y)
    (hf : Function.Injective f) (g : ι → X) (x : X) :
    x ∈ Submodule.span ℚ (Set.range g) ↔
    f x ∈ Submodule.span ℚ (Set.range (fun a => f (g a))) := by
  rw [Set.range_comp' f g,← Submodule.map_span]
  constructor
  · exact fun hx => ⟨x,hx,rfl⟩
  · rintro ⟨y,hy,he⟩
    exact hf he ▸ hy

theorem higher_span_iff (n : ℕ) (hn : 2 ≤ n) (y : Part F n) :
    inWeight F n y ∈ Submodule.span ℚ (Set.range (fullLi F n)) ↔
      (weightEquiv F n y).val ∈ Submodule.span ℚ (Set.range (fun a : Fˣ =>
        -projectedIntegral F (1 :: List.replicate (n-1) 0) a.val)) := by
  let i := LinearMap.inl ℚ (Space (W F)) (Full.G F)
  have hi : Function.Injective i := fun _ _ h => congrArg Prod.fst h
  rw [span_iff_image (toFull F).toLinearMap (toFull F).injective,
    span_iff_image i hi]
  simp only [LinearEquiv.coe_coe,toFull_inWeight,fullLi_high F n hn]
  rfl

/-- Domain of CMRR 42 before removing weight one. The truncated cut
is taken on the image under projection to the higher summand. -/
def FullClassicalSpan : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∀ x : fullWeight F n,
    x.val ∈ Submodule.span ℚ (Set.range (fullLi F n)) ↔
      (formal F).d (toFull F x.val).1 = 0

end NumberFieldAudit
namespace NumberFieldAudit
variable (F : Type) [Field F] [NumberField F]

theorem full_classical (h : ClassicalSpan F) : FullClassicalSpan F := by
  intro n hn x
  by_cases he : n = 1
  · subst n
    obtain ⟨hm,hz⟩ := one_whole F x.val x.property
    rw [hz,map_zero]
    exact iff_of_true hm rfl
  have hn' : 2 ≤ n := by omega
  obtain ⟨x,hx⟩ := x
  rw [fullWeight,if_neg he] at hx
  obtain ⟨y,rfl⟩ := hx
  change inWeight F n y ∈ _ ↔ (formal F).d (toFull F (inWeight F n y)).1 = 0
  rw [higher_span_iff F n hn',toFull_inWeight]
  exact h n hn (weightEquiv F n y)

end NumberFieldAudit
#print axioms NumberFieldAudit.fullLi_high
#print axioms NumberFieldAudit.span_iff_image
#print axioms NumberFieldAudit.higher_span_iff
#print axioms NumberFieldAudit.full_classical
#print axioms NumberFieldAudit.fullLi_one
#print axioms NumberFieldAudit.one_span
#print axioms NumberFieldAudit.one_whole
