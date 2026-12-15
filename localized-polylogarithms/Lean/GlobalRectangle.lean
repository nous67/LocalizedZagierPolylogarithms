import BoxLoss
import AmbientTile
import TilePartition
/-!
# Uniform error for rectangles in integral-basis coordinates

A tile crossing either face of a coordinate interval is charged at
most once. The resulting constant is independent of the rectangle
and the number of retained tiles.
-/
noncomputable section
open NumberField Finset MeasureTheory TileStatement
open scoped Classical
namespace GlobalRectangle
open TilePartition
variable {F : Type} [Field F] [NumberField F] {J C : Type*} [Fintype J]
    (b : Module.Basis J ℤ (𝓞 F)) {M : ℕ} (T : Finset (𝓞 F))
    (μ : Measure (J → ℝ)) [IsProbabilityMeasure μ]
    {Z : Finset (𝓞 F)} {W cap X ε H R D : ℝ} {u : Sample F C}
    {ρ : (J → ℝ) → ℝ}

theorem estimate (hH : 0 < H) (hM : 0 < M)
    (G : Good Z (fun z => TileProgression.points b (M • z) M) W cap X ε u) (hT : T ⊆ Z)
    (i : C) (q : Ideal (𝓞 F)) (hq : q ≠ ⊥) (hn : (Ideal.absNorm q : ℝ) ≤ X)
    (v : 𝓞 F ⧸ q) (hv : IsUnit v) (hε : 0 ≤ ε)
    (hm : 0 < μ.real (⋃ z ∈ T, AmbientTile.cell b H M z))
    (hR : 0 ≤ R) (hD : 0 ≤ D)
    (hr : ∀ z ∈ T, ∀ y ∈ AmbientTile.cell b H M z, ‖y‖ ≤ R)
    (hf : Continuous ρ) (hB : ∀ y, ρ y ≤ D)
    (heq : ∀ s, MeasurableSet s → μ.real s = ∫ x in s, ρ x)
    (A : Set (J → ℝ)) (hA : MeasurableSet A) {l r : J → ℝ} (hbox : BoxLoss.Rectangle A l r) :
    |(∑ x ∈ T.biUnion (tile b M) with Ideal.Quotient.mk q x = v ∧ AmbientTile.scaled b H x ∈ A,
      mix b M (coeff T μ (AmbientTile.cell b H M)) (u.2 i) x) -
      1 / (Nat.card (𝓞 F ⧸ q)ˣ : ℝ) * μ.real A| ≤
      ε + (4 * Fintype.card J * (2*R)^(Fintype.card J - 1) * ((M:ℝ)/H) * D) +
        (1 - μ.real (⋃ z ∈ T, AmbientTile.cell b H M z)) := by
  let S := AmbientTile.cell b H M
  let B := T.filter (fun z => (∃ y ∈ S z, y ∈ A) ∧ (∃ y ∈ S z, y ∉ A))
  have hs : ∀ z, MeasurableSet (S z) := AmbientTile.measurable_cell b H M
  have hd (U : Finset (𝓞 F)) : (↑U : Set (𝓞 F)).PairwiseDisjoint S :=
    fun _ _ _ _ h => AmbientTile.disjoint b hH hM h
  have hg (z : 𝓞 F) (hz : z ∈ T) (hb : z ∉ B) (x : 𝓞 F)
      (hx : x ∈ tile b M z) (y : J → ℝ) (hy : y ∈ S z) :
      AmbientTile.scaled b H x ∈ A ↔ y ∈ A := by
    have hx' : AmbientTile.scaled b H x ∈ S z := (AmbientTile.scaled_mem b hH x z).mpr
      (by simpa only [nsmul_eq_mul] using hx)
    constructor
    · intro ha
      by_contra nh
      exact hb (mem_filter.mpr ⟨hz, ⟨_,hx',ha⟩, ⟨_,hy,nh⟩⟩)
    · intro ha
      by_contra nh
      exact hb (mem_filter.mpr ⟨hz, ⟨_,hy,ha⟩, ⟨_,hx',nh⟩⟩)
  have hl := good_rectangle b M T μ S hM G hT i q hq hn v hv hε
    (fun z _ => hs z) (hd T) hm A hA (fun x => AmbientTile.scaled b H x ∈ A) B hg
  refine hl.trans (add_le_add (add_le_add le_rfl ?_) le_rfl)
  let U := T.filter (fun z => z ∈ B)
  have hcross (z : 𝓞 F) (hz : z ∈ U) :
      (∃ x ∈ S z, x ∈ A) ∧ (∃ x ∈ S z, x ∉ A) :=
    (mem_filter.mp (mem_filter.mp hz).2).2
  have hsize (z : 𝓞 F) (hz : z ∈ U) (y : J → ℝ) (hy : y ∈ S z) (j : J) :
      |y j| ≤ R := by
    have h := (pi_norm_le_iff_of_nonneg hR).mp (hr z (mem_filter.mp hz).1 y hy) j
    rwa [Real.norm_eq_abs] at h
  calc
    _ = ∑ z ∈ U, ∫ y in S z, ρ y := sum_congr rfl fun z _ => heq (S z) (hs z)
    _ ≤ _ := BoxLoss.crossing hbox hR (by positivity) hf hD U S
      (fun z _ => hs z) (hd U) hsize (fun _ _ y _ => hB y)
      (fun _ _ _ hx _ hy => AmbientTile.distance b hH hx hy) hcross

end GlobalRectangle
#print axioms GlobalRectangle.estimate
