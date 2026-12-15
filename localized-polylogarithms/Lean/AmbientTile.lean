import BoxLoss
import TileProgression
import TileWindow

/-!
# Half-open real cells and translated integral cubes

The coordinates are the real extension of the integral basis. A lower
corner is indexed by an algebraic integer, obtained by rounding down in
each coordinate. This works without excluding points on shared faces.
-/

noncomputable section

open NumberField MeasureTheory Finset
open scoped Classical
namespace AmbientTile

variable {F : Type} [Field F] {J : Type*} [Fintype J]
  (b : Module.Basis J ℤ (𝓞 F)) {H : ℝ} {M : ℕ}

def scaled (H : ℝ) (x : 𝓞 F) : J → ℝ := fun i => (b.equivFun x i : ℝ) / H

def cell (H : ℝ) (M : ℕ) (z : 𝓞 F) : Set (J → ℝ) :=
  {y | ∀ i, (M:ℝ)/H * (b.equivFun z i : ℝ) ≤ y i ∧
              y i < (M:ℝ)/H * ((b.equivFun z i : ℝ)+1)}

def index (H : ℝ) (M : ℕ) (y : J → ℝ) : 𝓞 F :=
  b.equivFun.symm (fun i => ⌊y i / ((M:ℝ)/H)⌋)

theorem mem_cell (hH : 0 < H) (hM : 0 < M) (y : J → ℝ) (z : 𝓞 F) :
    y ∈ cell b H M z ↔ index b H M y = z := by
  have hw : 0 < (M:ℝ)/H := by positivity
  rw [index, ← b.equivFun.injective.eq_iff, LinearEquiv.apply_symm_apply, funext_iff]
  refine forall_congr' fun i => ?_
  rw [Int.floor_eq_iff, le_div_iff₀ hw, div_lt_iff₀ hw, mul_comm ((M:ℝ)/H),
    mul_comm ((M:ℝ)/H)]

theorem partition (hH : 0 < H) (hM : 0 < M) (y : J → ℝ) :
    ∃! z, y ∈ cell b H M z :=
  ⟨index b H M y, (mem_cell b hH hM y _).mpr rfl,
    fun z hz => ((mem_cell b hH hM y z).mp hz).symm⟩

theorem disjoint (hH : 0 < H) (hM : 0 < M) {z z' : 𝓞 F} (hz : z ≠ z') :
    Disjoint (cell b H M z) (cell b H M z') := by
  apply Set.disjoint_left.mpr
  intro y hy hy'
  exact hz (((mem_cell b hH hM y z).mp hy).symm.trans ((mem_cell b hH hM y z').mp hy'))

theorem scaled_mem (hH : 0 < H) (x z : 𝓞 F) :
    scaled b H x ∈ cell b H M z ↔ x ∈ TileProgression.points b (M • z) M := by
  rw [TileProgression.mem_points, map_sub, map_nsmul]
  refine forall_congr' fun i => ?_
  rw [Pi.sub_apply, Pi.smul_apply, nsmul_eq_mul]
  simp only [scaled, div_mul_eq_mul_div,
    div_le_div_iff_of_pos_right hH, div_lt_div_iff_of_pos_right hH]
  rw [mul_add, mul_one]
  norm_cast
  omega

theorem cell_eq (H : ℝ) (M : ℕ) (z : 𝓞 F) :
    cell b H M z = Set.univ.pi (fun i => Set.Ico ((M:ℝ)/H * (b.equivFun z i : ℝ))
      ((M:ℝ)/H * ((b.equivFun z i : ℝ)+1))) := by
  ext y
  exact Set.mem_univ_pi.symm

theorem measurable_cell (H : ℝ) (M : ℕ) (z : 𝓞 F) :
    MeasurableSet (cell b H M z) := by
  rw [cell_eq]
  exact MeasurableSet.pi (Set.countable_univ) (fun _ _ => measurableSet_Ico)

theorem volume (hH : 0 < H) (M : ℕ) (z : 𝓞 F) :
    MeasureTheory.volume.real (cell b H M z) = ((M:ℝ)/H)^Fintype.card J := by
  rw [measureReal_def, cell_eq, volume_pi_pi]
  simp only [Real.volume_Ico, mul_add, mul_one, add_sub_cancel_left, prod_const, card_univ,
    ENNReal.toReal_pow, ENNReal.toReal_ofReal (show 0 ≤ (M:ℝ)/H by positivity)]

theorem distance (hH : 0 < H) {z : 𝓞 F} {x y : J → ℝ}
    (hx : x ∈ cell b H M z) (hy : y ∈ cell b H M z) :
    dist x y ≤ (M:ℝ) / H := by
  rw [dist_eq_norm]
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  rw [Pi.sub_apply, Real.norm_eq_abs, abs_le]
  have h₁ := hx i
  have h₂ := hy i
  constructor <;> linarith only [h₁, h₂]

theorem diameter (hH : 0 < H) (M : ℕ) (z : 𝓞 F) :
    Metric.diam (cell b H M z) ≤ (M:ℝ) / H :=
  Metric.diam_le_of_forall_dist_le (by positivity) (fun _ hx _ hy => distance b hH hx hy)

/-- All cells intersecting a bounded region have their centers in the
same fixed scaled embedding window. -/
theorem mem_centers [NumberField F] (hH : 0 < H) (hM : 0 < M) (hm : (M:ℝ) ≤ H)
    {R : ℝ} (hR : 0 ≤ R) {y : J → ℝ} {z : 𝓞 F}
    (hy : y ∈ cell b H M z) (hr : ‖y‖ ≤ R) :
    z ∈ TileWindow.centers F ((R+1) * TileWindow.radius b 0) H M := by
  have hm' : 0 < (M:ℝ) := by exact_mod_cast hM
  have hw := div_le_one_of_le₀ hm hH.le
  have hc (i : J) : |(b.equivFun z i:ℝ)| ≤ (R+1) * H / M := by
    have hi := (pi_norm_le_iff_of_nonneg hR).mp hr i
    rw [Real.norm_eq_abs, abs_le] at hi
    have hz := hy i
    rw [le_div_iff₀ hm', ← div_le_iff₀ hH, mul_comm _ (M:ℝ),
      ← div_mul_eq_mul_div, ← abs_of_nonneg (div_nonneg hm'.le hH.le), ← abs_mul, abs_le]
    constructor <;> linarith only [hi, hz, hw]
  rw [TileWindow.mem_centers]
  intro σ
  let g := σ.comp (algebraMap (𝓞 F) F)
  have he : g z = ∑ i, b.equivFun z i • g (b i) := by
    conv_lhs => rw [← b.sum_repr z]
    rw [map_sum]
    exact sum_congr rfl fun i _ => map_zsmul g _ _
  change ‖g z‖ ≤ _
  rw [he]
  have hsum : ∑ i, ‖g (b i)‖ ≤ TileWindow.radius b 0 := by
    rw [TileWindow.radius, zero_add]
    exact single_le_sum (f := fun ψ : F →+* ℂ => ∑ i, ‖ψ (algebraMap (𝓞 F) F (b i))‖)
      (fun _ _ => sum_nonneg fun _ _ => norm_nonneg _) (mem_univ σ)
  calc
    _ ≤ ((R+1) * H / M) * ∑ i, ‖g (b i)‖ := by
      rw [mul_sum]
      refine norm_sum_le_of_le _ fun i _ => ?_
      rw [norm_zsmul ℂ, Complex.norm_intCast]
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      exact_mod_cast hc i
    _ ≤ ((R+1) * H / M) * TileWindow.radius b 0 :=
      mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = _ := by ring

open scoped NNReal

variable {L : ℝ≥0} {ρ : (J → ℝ) → ℝ} {B R : ℝ} {Z : Set (J → ℝ)}

def mass (H : ℝ) (M : ℕ) (ρ : (J → ℝ) → ℝ) (z : 𝓞 F) : ℝ :=
  ∫ x in cell b H M z, ρ x

theorem mass_le (hH : 0 < H) (M : ℕ) (z : 𝓞 F) (hf : LipschitzWith L ρ)
    (hB : ∀ x, ρ x ≤ B) :
    mass b H M ρ z ≤ B*((M:ℝ)/H)^Fintype.card J := by
  let a := fun i => (M:ℝ)/H * (b.equivFun z i : ℝ)
  have he : cell b H M z = BoxLoss.cube a ((M:ℝ)/H) := by
    rw [cell_eq, BoxLoss.cube]
    simp only [a, mul_add, mul_one]
  rw [mass, he]
  exact BoxLoss.cube_mass a (by positivity) hf.continuous (fun x _ => hB x)

theorem cap (hH : 0 < H) (M : ℕ) (z : 𝓞 F) (hf : LipschitzWith L ρ)
    (hB : ∀ x, ρ x ≤ B) (hnn : ∀ x, 0 ≤ ρ x) :
    0 ≤ mass b H M ρ z ∧ mass b H M ρ z ≤ B*((M:ℝ)/H)^Fintype.card J :=
  ⟨integral_nonneg hnn, mass_le b hH M z hf hB⟩

variable [NumberField F]

/-- Finite because all relevant cells belong to the given window. -/
def retained (H : ℝ) (M : ℕ) (R : ℝ) (Z : Set (J → ℝ)) : Finset (𝓞 F) :=
  (TileWindow.centers F ((R+1)*TileWindow.radius b 0) H M).filter
    (fun z => closure (cell b H M z) ⊆ Z)

def region (H : ℝ) (M : ℕ) (R : ℝ) (Z : Set (J → ℝ)) : Set (J → ℝ) :=
  ⋃ z ∈ retained b H M R Z, cell b H M z

theorem region_subset (H : ℝ) (M : ℕ) (R : ℝ) (Z : Set (J → ℝ)) :
    region b H M R Z ⊆ Z := by
  intro x hx
  obtain ⟨z, hz, hy⟩ := Set.mem_iUnion₂.mp hx
  exact (mem_filter.mp hz).2 (subset_closure hy)

theorem measurable_region (H : ℝ) (M : ℕ) (R : ℝ) (Z : Set (J → ℝ)) :
    MeasurableSet (region b H M R Z) :=
  Finset.measurableSet_biUnion _ (fun z _ => measurable_cell b H M z)

theorem region_lower (hH : 0 < H) (hM : 0 < M) (hm : (M:ℝ) ≤ H)
    (hR : 0 ≤ R) (hk : IsCompact Z) (hb : ∀ x ∈ Z, ‖x‖ ≤ R)
    (hf : LipschitzWith L ρ) (hz : ∀ x ∉ Z, ρ x = 0) (hprob : (∫ x in Z, ρ x) = 1) :
    1 - MeasureTheory.volume.real Z * (L:ℝ) * ((M:ℝ)/H) ≤
      ∫ x in region b H M R Z, ρ x := by
  refine BoxLoss.retained (by positivity) hk (region_subset b H M R Z)
    (measurable_region b H M R Z) hf hprob hz (cell b H M)
    (fun x _ => (partition b hH hM x).exists)
    (fun _ _ hx _ hy => distance b hH hx hy) ?_
  intro z hc x hx
  have hwin := mem_centers b hH hM hm hR hx (hb x (hc (subset_closure hx)))
  exact Set.mem_iUnion₂.mpr ⟨z, mem_filter.mpr ⟨hwin, hc⟩, hx⟩

theorem total (hH : 0 < H) (hM : 0 < M) (hm : (M:ℝ) ≤ H)
    (hR : 0 ≤ R) (hk : IsCompact Z) (hb : ∀ x ∈ Z, ‖x‖ ≤ R)
    (hf : LipschitzWith L ρ) (hz : ∀ x ∉ Z, ρ x = 0)
    (hprob : (∫ x in Z, ρ x) = 1) (hnn : ∀ x, 0 ≤ ρ x) :
    1 - MeasureTheory.volume.real Z * (L:ℝ) * ((M:ℝ)/H) ≤
      (∑ z ∈ retained b H M R Z, mass b H M ρ z) ∧
    (∑ z ∈ retained b H M R Z, mass b H M ρ z) ≤ 1 := by
  have hi : IntegrableOn ρ Z := hf.continuous.continuousOn.integrableOn_compact hk
  have h : (∫ x in region b H M R Z, ρ x) = ∑ z ∈ retained b H M R Z, mass b H M ρ z := by
    refine integral_biUnion_finset _ (fun z _ => measurable_cell b H M z)
      (fun _ _ _ _ hn => disjoint b hH hM hn) ?_
    intro z hz'
    exact hi.mono_set (fun _ hx => (mem_filter.mp hz').2 (subset_closure hx))
  rw [← h]
  refine ⟨region_lower b hH hM hm hR hk hb hf hz hprob, ?_⟩
  exact (setIntegral_mono_set hi (Filter.Eventually.of_forall hnn)
    (Filter.Eventually.of_forall fun _ hx => region_subset b H M R Z hx)).trans_eq hprob

/-- The exact weights needed by the finite mixture of the tile laws.
There is no condition on the regularity of the boundary of Z. -/
theorem weights (μ : Measure (J → ℝ)) [IsProbabilityMeasure μ]
    (hμ : ∀ s, MeasurableSet s → μ.real s = ∫ x in s, ρ x)
    (hH : 0 < H) (hM : 0 < M) (hm : (M:ℝ) ≤ H)
    (hR : 0 ≤ R) (hk : IsCompact Z) (hb : ∀ x ∈ Z, ‖x‖ ≤ R)
    (hf : LipschitzWith L ρ) (hz : ∀ x ∉ Z, ρ x = 0) (hB : ∀ x, ρ x ≤ B) :
    1 - MeasureTheory.volume.real Z * (L:ℝ) * ((M:ℝ)/H) ≤
      (∑ z ∈ retained b H M R Z, μ.real (cell b H M z)) ∧
    (∑ z ∈ retained b H M R Z, μ.real (cell b H M z)) ≤ 1 ∧
    ∀ z, μ.real (cell b H M z) ≤ B*((M:ℝ)/H)^Fintype.card J := by
  have hprob : (∫ x in Z, ρ x) = 1 := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero hz,
      ← MeasureTheory.setIntegral_univ, ← hμ _ MeasurableSet.univ, measureReal_univ_eq_one]
  have hs : μ.real (region b H M R Z) =
      ∑ z ∈ retained b H M R Z, μ.real (cell b H M z) := by
    refine measureReal_biUnion_finset ?_ (fun z _ => measurable_cell b H M z)
    exact fun _ _ _ _ hn => disjoint b hH hM hn
  rw [← hs]
  refine ⟨?_, (measureReal_mono (Set.subset_univ _)).trans_eq measureReal_univ_eq_one, ?_⟩
  · rw [hμ _ (measurable_region b H M R Z)]
    exact region_lower b hH hM hm hR hk hb hf hz hprob
  · intro z
    rw [hμ _ (measurable_cell b H M z)]
    exact mass_le b hH M z hf hB

end AmbientTile
#print axioms AmbientTile.mem_cell
#print axioms AmbientTile.partition
#print axioms AmbientTile.disjoint
#print axioms AmbientTile.scaled_mem
#print axioms AmbientTile.measurable_cell
#print axioms AmbientTile.volume
#print axioms AmbientTile.distance
#print axioms AmbientTile.diameter
#print axioms AmbientTile.mem_centers
#print axioms AmbientTile.cap
#print axioms AmbientTile.total
#print axioms AmbientTile.weights
