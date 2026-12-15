import TileWindow

/-!
# Uniformly bounded generators at a fixed scale

For generators of a single ideal, division by any one of the generators
takes the entire fibre into a fixed integral window. The argument uses only
one direction of divisibility. It also works for multiples of an element
whose conjugates all have a fixed lower bound at the same scale.
-/

noncomputable section
open NumberField Finset
open scoped Classical
namespace GeneratorBound

variable {F : Type} [Field F] [NumberField F]

/-- The quotient is integral and has bounded conjugates at all embeddings. -/
theorem quotient {x y : 𝓞 F} {a b H : ℝ} (ha : 0 < a) (_hb : 0 ≤ b) (hH : 0 < H)
    (hx : ∀ σ : F →+* ℂ, ‖σ (algebraMap (𝓞 F) F x)‖ ≤ b * H)
    (hy : ∀ σ : F →+* ℂ, a * H ≤ ‖σ (algebraMap (𝓞 F) F y)‖)
    (hdiv : y ∣ x) :
    ∃ u ∈ TileWindow.centers F (b/a) 1 1, y * u = x := by
  obtain ⟨u, rfl⟩ := hdiv
  refine ⟨u, TileWindow.mem_centers.mpr ?_, rfl⟩
  intro σ
  have hu := hx σ
  rw [map_mul, map_mul, norm_mul] at hu
  rw [Nat.cast_one, mul_one, div_one, le_div_iff₀ ha]
  apply le_of_mul_le_mul_right _ hH
  rw [mul_assoc, mul_comm]
  exact (mul_le_mul_of_nonneg_right (hy σ) (norm_nonneg _)).trans hu

theorem count (A : Finset (𝓞 F)) {a b H : ℝ} (ha : 0 < a) (_hb : 0 ≤ b) (hH : 0 < H)
    (h : ∀ x ∈ A, ∀ σ : F →+* ℂ, a * H ≤ ‖σ (algebraMap (𝓞 F) F x)‖ ∧
      ‖σ (algebraMap (𝓞 F) F x)‖ ≤ b * H) (I : Ideal (𝓞 F)) :
    (A.filter (fun x => Ideal.span {x} = I)).card ≤
      (TileWindow.centers F (b/a) 1 1).card := by
  let T := A.filter (fun x => Ideal.span {x} = I)
  by_cases hT : T.Nonempty
  · obtain ⟨y, hy⟩ := hT
    obtain ⟨hya, hyi⟩ := mem_filter.mp hy
    have hsub : T ⊆ (TileWindow.centers F (b/a) 1 1).image (fun u => y * u) := by
      intro x hx
      obtain ⟨hxa, hxi⟩ := mem_filter.mp hx
      have hd : y ∣ x := Ideal.span_singleton_le_span_singleton.mp (hxi.trans hyi.symm).le
      exact mem_image.mpr (quotient ha _hb hH (fun σ => (h x hxa σ).2)
        (fun σ => (h y hya σ).1) hd)
    exact (card_le_card hsub).trans card_image_le
  · change T.card ≤ _
    rw [not_nonempty_iff_eq_empty.mp hT, card_empty]
    exact Nat.zero_le _

open NumberField.mixedEmbedding (mixedSpace normAtPlace)

/-- Single upper and strictly positive lower bounds over a compact set
avoiding every coordinate hyperplane. -/
theorem bounds {Z : Set (mixedSpace F)} (hk : IsCompact Z)
    (hz : ∀ y ∈ Z, ∀ w, normAtPlace w y ≠ 0) :
    ∃ a b : ℝ, 0 < a ∧ 1 ≤ b ∧ ∀ y ∈ Z, ∀ w, a ≤ normAtPlace w y ∧ normAtPlace w y ≤ b := by
  let S : Set ℝ := {1} ∪ ⋃ w : InfinitePlace F, normAtPlace w '' Z
  have hs : IsCompact S := isCompact_singleton.union (isCompact_iUnion fun w =>
    hk.image (mixedEmbedding.continuous_normAtPlace w))
  have h1 : 1 ∈ S := Or.inl rfl
  obtain ⟨a,ha⟩ := hs.exists_isLeast ⟨1,h1⟩
  obtain ⟨b,hb⟩ := hs.exists_isGreatest ⟨1,h1⟩
  have hp : 0 < a := by
    rcases ha.1 with h | h
    · exact (Set.mem_singleton_iff.mp h).symm ▸ zero_lt_one
    · obtain ⟨w,y,hy,rfl⟩ := Set.mem_iUnion.mp h
      exact lt_of_le_of_ne (mixedEmbedding.normAtPlace_nonneg _ _) (hz y hy w).symm
  refine ⟨a,b,hp,hb.2 h1,fun y hy w => ?_⟩
  have h : normAtPlace w y ∈ S := Or.inr (Set.mem_iUnion.mpr ⟨w,y,hy,rfl⟩)
  exact ⟨ha.2 h,hb.2 h⟩

theorem scaled_bounds {Z : Set (mixedSpace F)} (hk : IsCompact Z)
    (hz : ∀ y ∈ Z, ∀ w, normAtPlace w y ≠ 0) :
    ∃ a b : ℝ, 0 < a ∧ 1 ≤ b ∧ ∀ H : ℝ, 0 < H → ∀ x : 𝓞 F,
      H⁻¹ • mixedEmbedding F (algebraMap (𝓞 F) F x) ∈ Z →
      ∀ σ : F →+* ℂ, a * H ≤ ‖σ (algebraMap (𝓞 F) F x)‖ ∧
          ‖σ (algebraMap (𝓞 F) F x)‖ ≤ b * H := by
  obtain ⟨a,b,ha,hb,h⟩ := bounds hk hz
  refine ⟨a,b,ha,hb,fun H hH x hx σ => ?_⟩
  have hs := h _ hx (InfinitePlace.mk σ)
  rwa [mixedEmbedding.normAtPlace_smul, abs_of_pos (inv_pos.mpr hH),
    mixedEmbedding.normAtPlace_apply, InfinitePlace.apply, ← div_eq_inv_mul,
    le_div_iff₀ hH, div_le_iff₀ hH] at hs

/-- The generator count is bounded by one natural number for the entire
family of positive dilates of the compact set, for all ideals at once. -/
theorem compact_bound {Z : Set (mixedSpace F)} (hk : IsCompact Z)
    (hz : ∀ y ∈ Z, ∀ w, normAtPlace w y ≠ 0) :
    ∃ N : ℕ, ∀ H : ℝ, 0 < H → ∀ A : Finset (𝓞 F),
      (∀ x ∈ A, H⁻¹ • mixedEmbedding F (algebraMap (𝓞 F) F x) ∈ Z) →
      ∀ I : Ideal (𝓞 F), (A.filter (fun x => Ideal.span {x} = I)).card ≤ N := by
  obtain ⟨a,b,ha,hb,h⟩ := scaled_bounds hk hz
  exact ⟨(TileWindow.centers F (b/a) 1 1).card,fun H hH A hA I =>
    count A ha (zero_le_one.trans hb) hH (fun x hx => h H hH x (hA x hx)) I⟩

end GeneratorBound
#print axioms GeneratorBound.quotient
#print axioms GeneratorBound.count
#print axioms GeneratorBound.bounds
#print axioms GeneratorBound.scaled_bounds
#print axioms GeneratorBound.compact_bound
