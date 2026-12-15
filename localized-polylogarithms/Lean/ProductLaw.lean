import ResidueProduct
import ModeLift

/-!
# Product measures on tuples and their deterministic residues

Unit residues need only be supplied on the support. Values of the residue
map on zero-weight tuples do not affect the resulting concentration bound.
-/
noncomputable section
open NumberField Finset
open scoped Classical
namespace ProductLaw

variable {F : Type} [Field F] (A : Finset (𝓞 F)) (k : ℕ) (I : Ideal (𝓞 F))

/-- On a positive tuple each factor has positive mass and hence unit
residue. Extend the resulting product residue map to all tuples. -/
theorem units (a : Fin k → A → ℝ) (ha : ∀ i y, 0 ≤ a i y)
    (hunit : ∀ i y, 0 < a i y → IsUnit (Ideal.Quotient.mk I y.val)) :
    ∃ u : (Fin k → ↥A) → (𝓞 F ⧸ I)ˣ, ∀ y, 0 < (∏ i, a i (y i)) →
      (u y).val = Ideal.Quotient.mk I (∏ i, (y i).val) := by
  let p := fun y : Fin k → ↥A => Ideal.Quotient.mk I (∏ i, (y i).val)
  refine ⟨fun y => if h : IsUnit (p y) then h.unit else 1, ?_⟩
  intro y hy
  have hp : IsUnit (p y) := by
    unfold p
    rw [map_prod, IsUnit.prod_univ_iff]
    intro i
    exact hunit i (y i) (lt_of_le_of_ne (ha _ _) (prod_ne_zero_iff.mp hy.ne' i (mem_univ i)).symm)
  dsimp only; rw [dif_pos hp]
  exact hp.unit_spec

/-- The exact tuple mass is one for any family of normalized labels. -/
theorem total (a : Fin k → A → ℝ) (ht : ∀ i, ∑ y, a i y = 1) :
    ∑ y : Fin k → ↥A, ∏ i, a i (y i) = 1 := by
  rw [← Fintype.prod_sum (κ := fun _ : Fin k => ↥A) a]
  simp only [ht, prod_const_one]

theorem law [Fintype (𝓞 F ⧸ I)ˣ] (a : Fin k → A → ℝ)
    (u : (Fin k → ↥A) → (𝓞 F ⧸ I)ˣ)
    (ha : ∀ i y, 0 ≤ a i y) (ht : ∀ i, ∑ y, a i y = 1) :
    MixingTransfer.Law (ModeLift.residueLaw (fun y => ∏ i, a i (y i)) u) :=
  ModeLift.law _ _ (fun _ => prod_nonneg fun _ _ => ha _ _) (total A k a ht).le

/-- The pushed-forward mass in a unit residue is exactly the sum over
the corresponding congruence on the product, including zero-weight tuples. -/
theorem residue (a : Fin k → A → ℝ) (ha : ∀ i y, 0 ≤ a i y)
    (u : (Fin k → ↥A) → (𝓞 F ⧸ I)ˣ)
    (hu : ∀ y, 0 < (∏ i, a i (y i)) → (u y).val = Ideal.Quotient.mk I (∏ i, (y i).val))
    (v : (𝓞 F ⧸ I)ˣ) :
    (∑ y, ModeLift.residueLaw (fun y => ∏ i, a i (y i)) u y v) =
      ∑ y : Fin k → ↥A with Ideal.Quotient.mk I (∏ i, (y i).val) = v.val, ∏ i, a i (y i) := by
  rw [sum_filter]
  refine sum_congr rfl fun y _ => ?_
  by_cases hz : (∏ i, a i (y i)) = 0
  · simp only [ModeLift.residueLaw, hz, ite_self]
  have hy : 0 < (∏ i, a i (y i)) :=
    lt_of_le_of_ne (prod_nonneg fun _ _ => ha _ _) (Ne.symm hz)
  rw [ModeLift.residueLaw, ← hu y hy, Units.val_inj]

variable [NumberField F]

theorem cap (hI : I ≠ ⊥)
    {W l r H : ℝ} {K : ℕ} (hW : 1 < W) (hl : 0 < l) (hr : 0 ≤ r)
    (hH : 0 < H) (hK : (r*H)^Module.finrank ℚ F < W^(K+1))
    (hrough : ∀ x ∈ A, RoughPrime.rough F W x)
    (hbox : ∀ x ∈ A, ∀ σ : F →+* ℂ, l*H ≤ ‖σ (algebraMap (𝓞 F) F x)‖ ∧
      ‖σ (algebraMap (𝓞 F) F x)‖ ≤ r*H)
    (a : Fin k → A → ℝ) {L : ℝ} (hL : 0 ≤ L) (ha : ∀ i y, 0 ≤ a i y ∧ a i y ≤ L)
    (u : (Fin k → ↥A) → (𝓞 F ⧸ I)ˣ)
    (hu : ∀ y, 0 < (∏ i, a i (y i)) → (u y).val = Ideal.Quotient.mk I (∏ i, (y i).val))
    (v : (𝓞 F ⧸ I)ˣ) :
    (Ideal.absNorm I : ℝ) *
      (∑ y, ModeLift.residueLaw (fun y => ∏ i, a i (y i)) u y v) ≤
      max (Ideal.absNorm I : ℝ) ((4*(r*H)^k)^Module.finrank ℚ F) *
        ((((TileWindow.centers F (r/l) 1 1).card:ℝ) * 2^(k*K))^k * L^k) := by
  rw [residue A k I a (fun i y => (ha i y).1) u hu v]
  exact ResidueProduct.box A k I hI v.val hW hl hr hH hK hrough hbox a hL ha

end ProductLaw
#print axioms ProductLaw.units
#print axioms ProductLaw.total
#print axioms ProductLaw.law
#print axioms ProductLaw.residue
#print axioms ProductLaw.cap
