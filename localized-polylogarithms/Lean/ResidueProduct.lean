import ProductFibers
import IdealPacking

/-!
# Bounding the residue mass of products of rough elements

First count exact product values in one coset, then the tuples producing
each such value. The resulting bound is valid on an arbitrary subset of
the tuples in that coset. The k weights can be different, and so can their
supports after extension by zero to the same finite alphabet.
-/

noncomputable section
open NumberField Finset
open scoped Classical
namespace ResidueProduct

variable {F : Type} [Field F] [NumberField F]
omit [NumberField F] in

/-- The embedding radius of every product is at most (rH)^k. -/
theorem radius (A : Finset (𝓞 F)) {k : ℕ} {R : ℝ}
    (h : ∀ x ∈ A, ∀ σ : F →+* ℂ, ‖σ (algebraMap (𝓞 F) F x)‖ ≤ R)
    (y : Fin k → A) (σ : F →+* ℂ) :
    ‖σ (algebraMap (𝓞 F) F (∏ i, (y i).val))‖ ≤ R^k := by
  rw [map_prod, map_prod, norm_prod]
  calc
    _ ≤ ∏ _i : Fin k, R := prod_le_prod (fun _ _ => norm_nonneg _)
      (fun i _ => h _ (y i).property σ)
    _ = _ := by rw [prod_const, card_univ, Fintype.card_fin]

/-- A uniform estimate for a weighted set of tuples with products in a
common coset. No surjectivity to all lattice points in the coset is needed. -/
theorem tuple (A : Finset (𝓞 F)) (k : ℕ) (I : Ideal (𝓞 F)) (hI : I ≠ ⊥)
    {W l r H : ℝ} {K : ℕ} (hW : 1 < W) (hl : 0 < l) (hr : 0 ≤ r) (hH : 0 < H)
    (hK : (r*H)^Module.finrank ℚ F < W^(K+1))
    (hrough : ∀ x ∈ A, RoughPrime.rough F W x)
    (hbox : ∀ x ∈ A, ∀ σ : F →+* ℂ, l*H ≤ ‖σ (algebraMap (𝓞 F) F x)‖ ∧
      ‖σ (algebraMap (𝓞 F) F x)‖ ≤ r*H)
    (T : Finset (Fin k → ↥A))
    (hT : ∀ x ∈ T, ∀ y ∈ T, (∏ i, (x i).val) - (∏ i, (y i).val) ∈ I)
    (w : (Fin k → ↥A) → ℝ) {B : ℝ} (hB : 0 ≤ B) (hw : ∀ y ∈ T, w y ≤ B) :
    (Ideal.absNorm I : ℝ) * (∑ y ∈ T, w y) ≤
      max (Ideal.absNorm I : ℝ) ((4*(r*H)^k)^Module.finrank ℚ F) *
        ((((TileWindow.centers F (r/l) 1 1).card:ℝ) * 2^(k*K))^k * B) := by
  let p := fun y : Fin k → ↥A => ∏ i, (y i).val
  let U := (TileWindow.centers F (r/l) 1 1).card
  have hi : (↑(T.image p).card : ℝ) * Ideal.absNorm I ≤
      max (Ideal.absNorm I : ℝ) ((4*(r*H)^k)^Module.finrank ℚ F) := by
    refine IdealPacking.coset_count I hI (by positivity) _ ?_ ?_
    · intro x hx y hy
      obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
      obtain ⟨b,hb,rfl⟩ := mem_image.mp hy
      exact hT a ha b hb
    · intro x hx
      obtain ⟨a,_,rfl⟩ := mem_image.mp hx
      exact radius A (fun y hy σ => (hbox y hy σ).2) a
  have h0 (y : 𝓞 F) (hy : y ∈ A) : y ≠ 0 := by
    intro hy0
    have h := (hbox y hy (Classical.arbitrary (F →+* ℂ))).1
    rw [hy0, map_zero, map_zero, norm_zero] at h
    exact (not_le_of_gt (mul_pos hl hH)) h
  have ht : T.card ≤ (U*2^(k*K))^k * (T.image p).card := by
    refine card_le_mul_card_image T _ ?_
    intro v _
    refine le_trans (card_le_card (filter_subset_filter (fun y => p y = v) (subset_univ T))) ?_
    exact ProductFibers.count A k v hW h0 hrough (fun y hy => (ProductFibers.norm_le
      (fun σ => (hbox y hy σ).2)).trans_lt hK) (GeneratorBound.count A hl hr hH hbox)
  have ht' : (T.card:ℝ) ≤ ((U:ℝ)*2^(k*K))^k * (T.image p).card := by exact_mod_cast ht
  have hw' := sum_le_card_nsmul T w B hw
  rw [nsmul_eq_mul] at hw'
  calc
    _ ≤ (Ideal.absNorm I : ℝ) * (((U:ℝ)*2^(k*K))^k * (T.image p).card * B) :=
      mul_le_mul_of_nonneg_left (hw'.trans (mul_le_mul_of_nonneg_right ht' hB)) (by positivity)
    _ = (↑(T.image p).card : ℝ) * Ideal.absNorm I * (((U:ℝ)*2^(k*K))^k * B) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hi (by positivity)

/-- Residue mass estimate for k label-dependent weights. -/
theorem box (A : Finset (𝓞 F)) (k : ℕ) (I : Ideal (𝓞 F)) (hI : I ≠ ⊥)
    (v : 𝓞 F ⧸ I) {W l r H : ℝ} {K : ℕ} (hW : 1 < W) (hl : 0 < l) (hr : 0 ≤ r)
    (hH : 0 < H) (hK : (r*H)^Module.finrank ℚ F < W^(K+1))
    (hrough : ∀ x ∈ A, RoughPrime.rough F W x)
    (hbox : ∀ x ∈ A, ∀ σ : F →+* ℂ, l*H ≤ ‖σ (algebraMap (𝓞 F) F x)‖ ∧
      ‖σ (algebraMap (𝓞 F) F x)‖ ≤ r*H)
    (a : Fin k → A → ℝ) {L : ℝ} (hL : 0 ≤ L) (ha : ∀ i y, 0 ≤ a i y ∧ a i y ≤ L) :
    (Ideal.absNorm I : ℝ) *
      (∑ y : Fin k → ↥A with Ideal.Quotient.mk I (∏ i, (y i).val) = v, ∏ i, a i (y i)) ≤
      max (Ideal.absNorm I : ℝ) ((4*(r*H)^k)^Module.finrank ℚ F) *
        ((((TileWindow.centers F (r/l) 1 1).card:ℝ) * 2^(k*K))^k * L^k) := by
  refine tuple A k I hI hW hl hr hH hK hrough hbox _ ?_ _ (pow_nonneg hL _) ?_
  · intro x hx y hy
    exact Ideal.Quotient.eq.mp (((mem_filter.mp hx).2).trans ((mem_filter.mp hy).2).symm)
  · intro y _
    simpa using (prod_le_prod (s := (univ : Finset (Fin k)))
      (f := fun i => a i (y i)) (g := fun _ => L)
      (fun i _ => (ha i (y i)).1) (fun i _ => (ha i (y i)).2))

end ResidueProduct
#print axioms ResidueProduct.radius
#print axioms ResidueProduct.tuple
#print axioms ResidueProduct.box
