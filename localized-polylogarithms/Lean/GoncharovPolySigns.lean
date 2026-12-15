import GoncharovPolyInversion

/-!
# Splitting the simultaneous span into even and odd weights

Inversion of the unrestricted argument changes the sign of every even
coordinate and preserves every odd coordinate. This yields a criterion
for membership in the simultaneous span, and for generation of the entire
product, using two separate spans. Coordinates of the same parity remain
coupled.
-/
noncomputable section
open scoped Classical
namespace GoncharovCut.Presentation.Spec
set_option maxHeartbeats 4100000
set_option synthInstance.maxHeartbeats 370000
set_option maxRecDepth 3700

private theorem split_pair {A B C X : Type*} [AddCommGroup A] [Module ℚ A]
    [AddCommGroup B] [Module ℚ B] [AddCommGroup C] [Module ℚ C]
    (P : A →ₗ[ℚ] B) (Q : A →ₗ[ℚ] C)
    (joint : ∀ x y, P x = P y → Q x = Q y → x = y)
    (u : X → A) (ι : X → X) (hp : ∀ x, P (u (ι x)) = -P (u x))
    (hq : ∀ x, Q (u (ι x)) = Q (u x)) (z : A) :
    z ∈ Submodule.span ℚ (Set.range u) ↔
    P z ∈ Submodule.span ℚ (Set.range (P ∘ u)) ∧ Q z ∈ Submodule.span ℚ (Set.range (Q ∘ u)) := by
  let S := Submodule.span ℚ (Set.range u)
  rw [Set.range_comp,Set.range_comp,← Submodule.map_span,← Submodule.map_span]
  refine ⟨fun hz => ⟨⟨z,hz,rfl⟩,⟨z,hz,rfl⟩⟩,?_⟩
  have hu (x : X) : u x ∈ S := Submodule.subset_span (Set.mem_range_self x)
  have he : S.map P ≤ (S ⊓ LinearMap.ker Q).map P := by
    unfold S
    rw [Submodule.map_span,← Set.range_comp]
    apply Submodule.span_le.mpr
    rintro _ ⟨x,rfl⟩
    refine ⟨(2:ℚ)⁻¹ • (u x - u (ι x)),⟨S.smul_mem _ (S.sub_mem (hu x) (hu _)),?_⟩,?_⟩
    · change Q ((2:ℚ)⁻¹ • (u x - u (ι x))) = 0
      rw [map_smul,map_sub,hq,sub_self,smul_zero]
    · rw [map_smul,map_sub,hp,sub_neg_eq_add,← two_smul ℚ,
        inv_smul_smul₀ (by norm_num : (2:ℚ) ≠ 0)]
      rfl
  rintro ⟨hz,⟨y,hy,ey⟩⟩
  have ht : P (z-y) ∈ S.map P := by rw [map_sub]; exact Submodule.sub_mem _ hz ⟨y,hy,rfl⟩
  obtain ⟨t,⟨ht,hk⟩,et⟩ := he ht
  have e : t = z-y := joint _ _ et (by rw [map_sub,ey,sub_self]; exact hk)
  rw [e] at ht
  exact (sub_add_cancel z y) ▸ S.add_mem ht hy

variable (F : Type) [Field F] [Infinite F] (i : ℕ)

abbrev parityLetters (p : ℕ → Prop) :=
  ∀ j : {j : Fin (i+1) // p (degree i j)}, ↥((formal F).K (degree i j.val))

def parityProjection (p : ℕ → Prop) :
    (formal F).Letters i →ₗ[ℚ] parityLetters F i p :=
  LinearMap.pi fun j => LinearMap.proj j.val

theorem parityProjection_surjective (p : ℕ → Prop) :
    Function.Surjective (parityProjection F i p) := by
  intro y
  refine ⟨fun j => if h : p (degree i j) then y ⟨j,h⟩ else 0,?_⟩
  funext j
  exact dif_pos j.property

abbrev allColumns := (formal F).diagonal (degree i) (lower i) (id : Fˣ → Fˣ)

theorem allColumns_inv (x : Fˣ) (j : Fin (i+1)) :
    allColumns F i x⁻¹ j = (-1:ℚ)^(j.val+1) • allColumns F i x j := by
  apply Subtype.ext
  change (formal F).poly (j.val+2) ((x⁻¹ : Fˣ) : F) =
    (-1:ℚ)^(j.val+1) • (formal F).poly (j.val+2) (x:F)
  rw [Units.val_inv_eq_inv_val,formal_poly_inv_all]

theorem evenColumns_inv (x : Fˣ) :
    parityProjection F i Even (allColumns F i x⁻¹) =
      -parityProjection F i Even (allColumns F i x) := by
  funext j
  change allColumns F i x⁻¹ j.val = -allColumns F i x j.val
  have he : ¬ Even (j.val.val+1) := by
    have hp : Even ((j.val.val+1)+1) := j.property
    exact Nat.even_add_one.mp hp
  rw [allColumns_inv,neg_one_pow_eq_ite,if_neg he,neg_one_smul]

theorem oddColumns_inv (x : Fˣ) :
    parityProjection F i Odd (allColumns F i x⁻¹) =
      parityProjection F i Odd (allColumns F i x) := by
  funext j
  change allColumns F i x⁻¹ j.val = allColumns F i x j.val
  have he : Even (j.val.val+1) := by
    have hp : Odd ((j.val.val+1)+1) := j.property
    exact Nat.not_odd_iff_even.mp (Nat.odd_add_one.mp hp)
  rw [allColumns_inv,he.neg_one_pow,one_smul]

theorem mem_diagonal_iff_parity (z : (formal F).Letters i) :
    z ∈ Submodule.span ℚ (Set.range (allColumns F i)) ↔
    parityProjection F i Even z ∈
      Submodule.span ℚ (Set.range (parityProjection F i Even ∘ allColumns F i)) ∧
    parityProjection F i Odd z ∈
      Submodule.span ℚ (Set.range (parityProjection F i Odd ∘ allColumns F i)) := by
  refine split_pair _ _ ?_ _ (fun x => x⁻¹) (evenColumns_inv F i) (oddColumns_inv F i) z
  intro x y he ho
  funext j
  by_cases h : Even (degree i j)
  · exact congrFun he ⟨j,h⟩
  · exact congrFun ho ⟨j,Nat.not_even_iff_odd.mp h⟩

theorem diagonal_iff_parity :
    Submodule.span ℚ (Set.range ((formal F).diagonal (degree i) (lower i) id)) = ⊤ ↔
      Submodule.span ℚ (Set.range (parityProjection F i Even ∘ allColumns F i)) = ⊤ ∧
      Submodule.span ℚ (Set.range (parityProjection F i Odd ∘ allColumns F i)) = ⊤ := by
  constructor
  · intro hs
    have hu (z : (formal F).Letters i) := (mem_diagonal_iff_parity F i z).mp
      (show z ∈ Submodule.span ℚ (Set.range ((formal F).diagonal (degree i) (lower i) id))
        by rw [hs]; exact Submodule.mem_top)
    constructor
    · apply top_unique
      intro y _
      obtain ⟨z,rfl⟩ := parityProjection_surjective F i Even y
      exact (hu z).1
    · apply top_unique
      intro y _
      obtain ⟨z,rfl⟩ := parityProjection_surjective F i Odd y
      exact (hu z).2
  · rintro ⟨he,ho⟩
    apply top_unique
    intro z _
    apply (mem_diagonal_iff_parity F i z).mpr
    rw [he,ho]
    exact ⟨Submodule.mem_top,Submodule.mem_top⟩

end GoncharovCut.Presentation.Spec
open GoncharovCut.Presentation.Spec
#print axioms parityProjection_surjective
#print axioms allColumns_inv
#print axioms evenColumns_inv
#print axioms oddColumns_inv
#print axioms mem_diagonal_iff_parity
#print axioms diagonal_iff_parity
