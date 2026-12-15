import GoncharovSymmetry
import GoncharovDilogr
import GoncharovWeightTwo

/-!
# From the rational interval to localized weight-two generation

All triangles over ℚ are spanned by dilogarithm symbols with arguments
strictly between zero and one. For localization, one may therefore test a
general five-term vanishing statement on the quotient by the local span.
-/
noncomputable section
open scoped Classical
open GoncharovDilogr Goncharov PeriodCriterion
namespace GoncharovCut.Presentation.Spec
set_option maxHeartbeats 3600000
set_option synthInstance.maxHeartbeats 360000
set_option synthInstance.maxSize 820
set_option maxRecDepth 3700

theorem formal_poly_zero (F : Type*) [Field F] [Infinite F] : (formal F).poly 2 0 = 0 := by
  change -(formal F).cor [1,0,0] = 0
  have he : (formal F).cor [1,0,0] = 0 :=
    (formal F).sparse (fun _ => 1) [some 0,none,none] (by decide)
  rw [he,neg_zero]

theorem formal_five (F : Type*) [Field F] [Infinite F] :
    FiveRelation ((formal F).poly 2) := five_term

theorem formal_inv (F : Type*) [Field F] [Infinite F] (x : F) :
    (formal F).poly 2 x⁻¹ = -(formal F).poly 2 x :=
  (formal_five F).inv_all (formal_poly_zero F) (formal_poly_one F) x

theorem formal_reflect (F : Type*) [Field F] [Infinite F] (x : F) :
    (formal F).poly 2 (1-x) = -(formal F).poly 2 x :=
  (formal_five F).reflect_all (formal_poly_zero F) (formal_poly_one F) x

theorem weight_two_K (F : Type) [Field F] [Infinite F] :
    (formal F).K 2 = (formal F).weights 2 := by
  rw [← weight_two_first,Coalgebra.firstLayer,weight_two_D,Submodule.map_top,
    Submodule.range_subtype]

theorem weight_two_Ioo :
    (formal ℚ).weights 2 =
      Submodule.span ℚ ((formal ℚ).poly 2 '' Set.Ioo (0:ℚ) 1) := by
  rw [← weight_two_K]
  have h : (formal ℚ).K 2 =
      Submodule.span ℚ (Set.range fun x : ℚˣ => (formal ℚ).poly 2 x) :=
    (formal ℚ).primitive_span 0 id (weight_two_diagonal ℚ) 0
  refine le_antisymm ?_ (Submodule.span_le.mpr ?_)
  · rw [h,← (formal_five ℚ).span_range (formal_poly_zero ℚ) (formal_poly_one ℚ)]
    exact Submodule.span_mono (by rintro _ ⟨x,rfl⟩; exact ⟨(x:ℚ),rfl⟩)
  · rintro _ ⟨x,hx,rfl⟩
    exact (formal ℚ).poly_mem 2 le_rfl (Units.mk0 x hx.1.ne')

private theorem rational_region (η : ℝ) (q : ℚ)
    (h : |(q:ℝ)-1/2| < min η (1/4)) : region ℚ η q := by
  intro σ
  have he : σ.embedding q = (q:ℂ) := by
    simpa only [Rat.cast_id] using map_ratCast σ.embedding q
  rw [he,show (q:ℂ)-1/2 = (((q:ℝ)-1/2 : ℝ) : ℂ) by push_cast; rfl,
    Complex.norm_real,Real.norm_eq_abs]
  exact h

/-- Use the interval statement in the quotient by the proposed span. -/
theorem weight_two_claim_of_interval (η : ℝ) (hη : 0 < η)
    (hi : ∀ (V : Type) [AddCommGroup V] [Module ℚ V] (f : ℚ → V),
      FiveRelation f → ∀ r : ℝ, 0 < r →
      (∀ q : ℚ, |(q:ℝ)-1/2| < r → f q = 0) →
      ∀ q : ℚ, 0 < q → q < 1 → f q = 0) : Claim ℚ 0 η := by
  let S := Submodule.span ℚ (Set.range ((formal ℚ).symbols 0 (η:=η)))
  let P : (formal ℚ).Letters 0 →ₗ[ℚ] Space (W ℚ) :=
    ((formal ℚ).K (degree 0 0)).subtype.comp (LinearMap.proj 0)
  let U := S.map P
  let f : ℚ → Space (W ℚ) ⧸ U := fun q => U.mkQ ((formal ℚ).poly 2 q)
  have hf : FiveRelation f := by
    intro x y hx hx' hy hy' hxy
    simpa only [f,map_add,map_sub,map_zero] using congrArg U.mkQ (five_term x y hx hx' hy hy' hxy)
  have hz (q : ℚ) (hq : |(q:ℝ)-1/2| < min η (1/4)) : f q = 0 := by
    let a : Points ℚ η := ⟨q,rational_region η q hq⟩
    rw [show f q = U.mkQ ((formal ℚ).poly 2 q) from rfl,
      Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
    exact ⟨(formal ℚ).symbols 0 a,Submodule.subset_span (Set.mem_range_self a),rfl⟩
  have hw : (formal ℚ).weights 2 ≤ U := by
    rw [weight_two_Ioo]
    apply Submodule.span_le.mpr
    rintro _ ⟨q,hq,rfl⟩
    have he := hi _ f hf (min η (1/4)) (lt_min hη (by norm_num)) hz q hq.1 hq.2
    change U.mkQ ((formal ℚ).poly 2 q) = 0 at he
    rwa [Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero] at he
  have hS : S = ⊤ := by
    apply top_unique
    intro x _
    obtain ⟨y,hy,he⟩ := hw (show P x ∈ (formal ℚ).weights 2 from (x 0).property.1)
    have he' : y = x := by
      funext j
      obtain rfl : j = 0 := by omega
      exact Subtype.ext he
    exact he' ▸ hy
  exact ⟨hS,(formal ℚ).depthResult_of_generation 0 (asUnit (F:=ℚ) (η:=η)) hS
    (independent ℚ) (anti ℚ) (jacobi ℚ)⟩

end GoncharovCut.Presentation.Spec
open GoncharovCut.Presentation.Spec
#print axioms formal_inv
#print axioms formal_reflect
#print axioms weight_two_K
#print axioms weight_two_Ioo
#print axioms weight_two_claim_of_interval
