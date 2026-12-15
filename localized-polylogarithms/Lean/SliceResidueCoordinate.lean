import SliceResidueDiff

/-!
# Residues after isolating one rational coordinate

Here L can be a field of functions in several variables over k. An
equivalence e displays L as K(X) for one chosen coordinate, with the
other variables absorbed into K. The given k-derivation only needs to
kill the image of K and send that coordinate to one. A and B are elements
of L, and their membership in the constant field is a deduction.
-/

noncomputable section
namespace SliceResidue
set_option maxHeartbeats 1800000
variable {k K L : Type*} [Field k] [Field K] [Field L] [Algebra k L]
    (e : RatFunc K ≃+* L) (δ : Derivation k L L)
    (hC : ∀ c : K, δ (e (RatFunc.C c)) = 0) (hX : δ (e RatFunc.X) = 1)

/-- Transport a derivation and enlarge its field of scalars to K. -/
def pullback (hC : ∀ c : K, δ (e (RatFunc.C c)) = 0) :
    Derivation K (RatFunc K) (RatFunc K) where
  toFun f := e.symm (δ (e f))
  map_add' x y := by simp
  map_smul' c x := by
    change e.symm (δ (e (c • x))) = c • e.symm (δ (e x))
    rw [RatFunc.smul_eq_C_mul,map_mul,Derivation.leibniz,hC,smul_zero,add_zero,
      smul_eq_mul,map_mul,RingEquiv.symm_apply_apply,RatFunc.smul_eq_C_mul]
  leibniz' x y := by simp [Derivation.leibniz,smul_eq_mul]
  map_one_eq_zero' := by simp

include hC hX in
theorem coordinate_diff (f : L) :
    derivation K (e.symm f) = e.symm (δ f) := by
  have h : pullback e δ hC RatFunc.X = 1 := by
    change e.symm (δ (e RatFunc.X)) = 1
    rw [hX,map_one]
  rw [← derivation_unique _ h]
  change e.symm (δ (e (e.symm f))) = _
  rw [RingEquiv.apply_symm_apply]

variable [CharZero K]

include hC hX in
theorem coordinate_kernel (f : L) : δ f = 0 ↔ ∃ c : K, f = e (RatFunc.C c) := by
  constructor
  · intro h
    obtain ⟨c,hc⟩ := (kernel (e.symm f)).mp (by rw [coordinate_diff e δ hC hX,h,map_zero])
    exact ⟨c,by rw [← hc,RingEquiv.apply_symm_apply]⟩
  · rintro ⟨c,rfl⟩
    exact hC c

include hC hX in
theorem coordinate_residues {r A B : L} (hA : δ A = 0) (hB : δ B = 0)
    (h : δ r = A / e RatFunc.X + B / (1 - e RatFunc.X)) :
    A = 0 ∧ B = 0 ∧ δ r = 0 := by
  obtain ⟨a,rfl⟩ := (coordinate_kernel e δ hC hX A).mp hA
  obtain ⟨b,rfl⟩ := (coordinate_kernel e δ hC hX B).mp hB
  have hr : derivation K (e.symm r) = RatFunc.C a / RatFunc.X +
      RatFunc.C b / (1 - RatFunc.X) := by
    rw [coordinate_diff e δ hC hX,h]
    simp only [map_add,map_div₀,map_sub,map_one,RingEquiv.symm_apply_apply]
  obtain ⟨ha,hb,_⟩ := canonical_residues hr
  rw [ha,hb] at h ⊢
  simp [h]

end SliceResidue
#print axioms SliceResidue.coordinate_diff
#print axioms SliceResidue.coordinate_kernel
#print axioms SliceResidue.coordinate_residues
