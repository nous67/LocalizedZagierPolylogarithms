import Mathlib

/-!
# Integrating commuting differences on a finite abelian group

The data T(a,b) are required only when a belongs to a generating set.
The square identity on two generators implies every translate of T
differs from T by a gradient. Averaging those gradients gives a single
normalized potential for the centered data. There is no assumption on
the values of T away from the generators.
-/
noncomputable section
namespace GoncharovFarey

variable {G V : Type*} [CommGroup G] [AddCommGroup V]
  (S : Set G) (T : G → G → V)

private def good : Subgroup G where
  carrier := {k | ∃ d : G → V, ∀ a ∈ S, ∀ b, d (a*b) - d b = T a (k*b) - T a b}
  one_mem' := ⟨fun _ => 0,by intros; simp⟩
  mul_mem' := by
    rintro x y ⟨f,hf⟩ ⟨g,hg⟩
    refine ⟨fun b => f (y*b) + g b,?_⟩
    intro a ha b
    dsimp only
    rw [mul_left_comm y a,add_sub_add_comm,hf a ha,hg a ha,mul_assoc x y b]
    abel
  inv_mem' := by
    rintro x ⟨f,hf⟩
    refine ⟨fun b => -f (x⁻¹*b),?_⟩
    intro a ha b
    dsimp only
    rw [mul_left_comm x⁻¹ a,neg_sub_neg,← neg_sub,hf a ha,mul_inv_cancel_left,neg_sub]

theorem translated_gradient (hgen : Subgroup.closure S = ⊤)
    (hc : ∀ x ∈ S, ∀ y ∈ S, ∀ b, T x b + T y (x*b) = T y b + T x (y*b))
    (k : G) : ∃ d : G → V, ∀ a ∈ S, ∀ b, d (a*b) - d b = T a (k*b) - T a b := by
  have hg : Subgroup.closure S ≤ good S T := by
    apply (Subgroup.closure_le _).mpr
    intro x hx
    refine ⟨T x,fun a ha b => sub_eq_sub_iff_add_eq_add.mpr ?_⟩
    rw [add_comm (T x _),add_comm (T a (x*b))]
    exact hc a ha x hx b
  rw [hgen] at hg
  exact hg (show k ∈ (⊤ : Subgroup G) from Subgroup.mem_top k)

variable [Fintype G] [Module ℚ V]

theorem potential (hgen : Subgroup.closure S = ⊤)
    (hc : ∀ x ∈ S, ∀ y ∈ S, ∀ b, T x b + T y (x*b) = T y b + T x (y*b)) :
    ∃ F : G → V, F 1 = 0 ∧ ∀ a ∈ S, ∀ b,
      T a b = (Fintype.card G : ℚ)⁻¹ • (∑ k : G, T a k) + F b - F (a*b) := by
  choose d hd using translated_gradient S T hgen hc
  let f (b : G) := (Fintype.card G : ℚ)⁻¹ • (∑ k : G, d k b)
  refine ⟨fun b => f b - f 1,sub_self _,?_⟩
  intro a ha b
  have hsum : (∑ k : G, T a (k*b)) = ∑ k : G, T a k :=
    Fintype.sum_equiv (Equiv.mulRight b) _ _ (fun _ => rfl)
  have hn : (Fintype.card G : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  have e : f (a*b) - f b = (Fintype.card G : ℚ)⁻¹ • (∑ k : G, T a k) - T a b := by
    unfold f
    rw [← smul_sub,← Finset.sum_sub_distrib]
    simp_rw [fun k => hd k a ha b]
    rw [Finset.sum_sub_distrib,hsum,Finset.sum_const,Finset.card_univ,
      ← Nat.cast_smul_eq_nsmul ℚ,smul_sub,inv_smul_smul₀ hn]
  dsimp only
  rw [← sub_add_cancel (f (a*b)) (f b),e]
  abel


/-- Choose the other orientation for the potential. -/
theorem potential_rev (hgen : Subgroup.closure S = ⊤)
    (hc : ∀ x ∈ S, ∀ y ∈ S, ∀ b, T x b + T y (x*b) = T y b + T x (y*b)) :
    ∃ F : G → V, F 1 = 0 ∧ ∀ a ∈ S, ∀ b,
      T a b = (Fintype.card G : ℚ)⁻¹ • (∑ k : G, T a k) + F (a*b) - F b := by
  obtain ⟨F,hF,h⟩ := potential S T hgen hc
  refine ⟨fun b => -F b,by simp only [hF,neg_zero],?_⟩
  intro a ha b
  dsimp only
  rw [h a ha b]
  abel

/-- For an ordinary generator evaluate at one. For the sign generator
use antisymmetry of the two terms in an orbit. Both rules are allowed
to apply to the same group element. -/
theorem signed_potential (hgen : Subgroup.closure S = ⊤)
    (hc : ∀ x ∈ S, ∀ y ∈ S, ∀ b, T x b + T y (x*b) = T y b + T x (y*b)) :
    ∃ F : G → V, F 1 = 0 ∧
      (∀ a ∈ S, T a 1 = 0 → ∀ b, T a b = F a + F b - F (a*b)) ∧
      (∀ a ∈ S, (∀ b, T a b = -T a (a*b)) → ∀ b, T a b = F b - F (a*b)) := by
  obtain ⟨F,hF,h⟩ := potential S T hgen hc
  refine ⟨F,hF,?_,?_⟩
  · intro a ha hz b
    have e := h a ha 1
    rw [hz,hF,add_zero,mul_one] at e
    rw [h a ha b,sub_eq_zero.mp e.symm]
  · intro a ha hneg b
    have en : (∑ k : G, T a k) = -(∑ k : G, T a k) := by
      rw [← Finset.sum_neg_distrib]
      exact Fintype.sum_equiv (Equiv.mulLeft a) _ _ hneg
    have hz : (∑ k : G, T a k) = 0 := by
      have ht : (2:ℚ) • (∑ k : G, T a k) = 0 := by
        rw [two_smul]
        exact eq_neg_iff_add_eq_zero.mp en
      exact (smul_eq_zero.mp ht).resolve_left (by norm_num)
    rw [h a ha b,hz,smul_zero,zero_add]

end GoncharovFarey
#print axioms GoncharovFarey.translated_gradient
#print axioms GoncharovFarey.potential
#print axioms GoncharovFarey.potential_rev
#print axioms GoncharovFarey.signed_potential

