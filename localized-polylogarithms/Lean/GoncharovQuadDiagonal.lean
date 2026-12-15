import GoncharovSymmetryFormal

/-!
# Simultaneous generation in weights two and three

Inversion negates the first coordinate and fixes the second. Subtracting
the inverse argument and dividing by two gives a weight-two correction
that leaves the weight-three coordinate unchanged.
-/
noncomputable section
namespace GoncharovCut.Presentation.Spec
set_option maxHeartbeats 3600000
set_option synthInstance.maxHeartbeats 350000
set_option maxRecDepth 3400

private theorem pair_span {A B X : Type*} [AddCommGroup A] [Module ℚ A]
    [AddCommGroup B] [Module ℚ B] (P Q : A →ₗ[ℚ] B)
    (joint : ∀ x y, P x = P y → Q x = Q y → x = y)
    (u : X → A) (ι : X → X) (ho : ∀ x, P (u (ι x)) = -P (u x))
    (he : ∀ x, Q (u (ι x)) = Q (u x))
    (hp : ∀ z, P z ∈ Submodule.span ℚ (Set.range (fun x => P (u x))))
    (hq : ∀ z, Q z ∈ Submodule.span ℚ (Set.range (fun x => Q (u x)))) :
    Submodule.span ℚ (Set.range u) = ⊤ := by
  let S := Submodule.span ℚ (Set.range u)
  have hu (x : X) : u x ∈ S := Submodule.subset_span (Set.mem_range_self x)
  have hP : Submodule.span ℚ (Set.range (fun x => P (u x))) ≤
      (S ⊓ LinearMap.ker Q).map P := by
    apply Submodule.span_le.mpr
    rintro _ ⟨x,rfl⟩
    refine ⟨(2:ℚ)⁻¹ • (u x - u (ι x)),⟨S.smul_mem _ (S.sub_mem (hu x) (hu _)),?_⟩,?_⟩
    · change Q ((2:ℚ)⁻¹ • (u x - u (ι x))) = 0
      rw [map_smul,map_sub,he,sub_self,smul_zero]
    · rw [map_smul,map_sub,ho,sub_neg_eq_add,← two_smul ℚ,
        inv_smul_smul₀ (by norm_num : (2:ℚ) ≠ 0)]
  have hQ : Submodule.span ℚ (Set.range (fun x => Q (u x))) ≤ S.map Q := by
    apply Submodule.span_le.mpr
    rintro _ ⟨x,rfl⟩
    exact ⟨_,hu x,rfl⟩
  apply top_unique
  intro z _
  obtain ⟨y,hy,ey⟩ := hQ (hq z)
  obtain ⟨t,⟨ht,hk⟩,et⟩ := hP (hp (z-y))
  have e : t = z-y := joint _ _ et (by rw [map_sub,ey,sub_self]; exact hk)
  rw [e] at ht
  exact (sub_add_cancel z y) ▸ S.add_mem ht hy

variable (F : Type) [Field F] [Infinite F]

theorem quad_diagonal
    (hs : (formal F).weights 3 ≤
      Submodule.span ℚ (Set.range fun x : Fˣ => (formal F).poly 3 x))
    (hi : ∀ x : F, x ≠ 0 → (formal F).poly 3 x⁻¹ = (formal F).poly 3 x) :
    Submodule.span ℚ (Set.range ((formal F).diagonal (degree 1) (lower 1) id)) = ⊤ := by
  let P : (formal F).Letters 1 →ₗ[ℚ] Space (W F) :=
    ((formal F).K (degree 1 0)).subtype.comp (LinearMap.proj 0)
  let Q : (formal F).Letters 1 →ₗ[ℚ] Space (W F) :=
    ((formal F).K (degree 1 1)).subtype.comp (LinearMap.proj 1)
  refine pair_span P Q ?_ _ (fun x : Fˣ => x⁻¹) ?_ ?_ ?_ ?_
  · intro z y h₀ h₁
    funext i
    fin_cases i
    · exact Subtype.ext h₀
    · exact Subtype.ext h₁
  · intro x
    change (formal F).poly 2 ((x⁻¹ : Fˣ) : F) = -(formal F).poly 2 (x:F)
    rw [Units.val_inv_eq_inv_val,formal_inv]
  · intro x
    change (formal F).poly 3 ((x⁻¹ : Fˣ) : F) = (formal F).poly 3 (x:F)
    rw [Units.val_inv_eq_inv_val,hi x x.ne_zero]
  · intro z
    have he : (formal F).K 2 =
        Submodule.span ℚ (Set.range fun x : Fˣ => (formal F).poly 2 x) :=
      (formal F).primitive_span 0 id (weight_two_diagonal F) 0
    exact he ▸ (show P z ∈ (formal F).K 2 from (z 0).property)
  · intro z
    exact hs (z 1).property.1

end GoncharovCut.Presentation.Spec
#print axioms GoncharovCut.Presentation.Spec.quad_diagonal
