import TorusUnion

/-!
# Upper bounds from possibly overlapping arcs

For a nonnegative integrand, summing the integrals over all individual
arcs bounds the integral over any measurable part of their union. Only
the coordinate parametrization within each arc needs to be injective.
The conductor family can be arbitrary and vary with the height.
-/
noncomputable section
open NumberField WeightFive.FourierCount TorusExact TorusSum TorusUnion Finset Real Filter MeasureTheory
open scoped Classical
namespace UnionBound

/-- A finite measurable cover, counting the overlaps with multiplicity. -/
theorem cover {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] {μ : Measure Ω}
    {f : Ω → ℝ} (hi : Integrable f μ) (hn : ∀ x, 0 ≤ f x)
    (S : ι → Set Ω) (hs : ∀ i, MeasurableSet (S i))
    {U : Set Ω} (hm : MeasurableSet U) (hu : U ⊆ ⋃ i, S i) :
    (∫ x in U, f x ∂μ) ≤ ∑ i, ∫ x in S i, f x ∂μ := by
  let g := fun i => (S i).indicator f
  have hg (i) (_ : i ∈ univ) : Integrable (g i) μ := hi.indicator (hs i)
  rw [← integral_indicator hm]
  refine (integral_mono (hi.indicator hm) (integrable_finset_sum univ hg) ?_).trans ?_
  · intro x
    have hp (i) (_ : i ∈ univ) : 0 ≤ g i x := Set.indicator_nonneg (fun y _ => hn y) x
    by_cases hx : x ∈ U
    · obtain ⟨i,hix⟩ := Set.mem_iUnion.mp (hu hx)
      rw [Set.indicator_of_mem hx]
      exact (Set.indicator_of_mem hix f).symm.le.trans (single_le_sum hp (mem_univ i))
    · rw [Set.indicator_of_notMem hx]
      exact sum_nonneg hp
  · rw [integral_finset_sum univ hg]
    exact le_of_eq (sum_congr rfl fun i _ => integral_indicator (hs i))

variable {F : Type} [Field F] [NumberField F] {V : Finset (Ideal (𝓞 F))}

theorem integral (hV : ∀ q ∈ V, q ≠ ⊥) {Y b : ℝ} {t : ℕ}
    (hy : 0 < Y) (hs : 2*exp (b*t) < Y)
    (U : Set (UnitAddTorus (Axis F))) (hm : MeasurableSet U) (hu : U ⊆ region hV Y b t)
    (f : UnitAddTorus (Axis F) → ℝ) (hf : Continuous f) (hn : ∀ α, 0 ≤ f α) :
    (Y ^ Fintype.card (Axis F)) * (∫ α in U, f α ∂prob (Axis F)) ≤
      ∫ β in CenterIntegral.box (Axis F) b t, ∑ q : ↥V,
        ∑ θ ∈ finiteCenters (hV q.val q.property), f (TorusBox.scaled θ Y β) := by
  have hi : Integrable f (prob (Axis F)) :=
    hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have ha (i : Index hV) := (compact_arc Y b t i).measurableSet
  have hb : ∀ x ∈ CenterIntegral.box (Axis F) b t, ∀ j, |x j| < Y/2 := by
    intro x hx j
    exact lt_of_le_of_lt (abs_le.mpr ⟨hx.1 j,hx.2 j⟩) (by linarith)
  have hf' (i : Index hV) :
      IntegrableOn (fun β => f (TorusBox.scaled (point i) Y β))
        (CenterIntegral.box (Axis F) b t) :=
    (hf.comp (TorusBox.continuous_scaled _ _)).continuousOn.integrableOn_compact isCompact_Icc
  refine (mul_le_mul_of_nonneg_left (cover hi hn (arc Y b t) ha hm hu) (by positivity)).trans ?_
  rw [Finset.mul_sum]
  apply le_of_eq
  calc
    _ = ∑ i : Index hV, ∫ β in CenterIntegral.box (Axis F) b t, f (TorusBox.scaled (point i) Y β) :=
      sum_congr rfl fun i _ => TorusBox.integral_scaled (point i) hy measurableSet_Icc hb f hf
    _ = ∫ β in CenterIntegral.box (Axis F) b t, ∑ i : Index hV, f (TorusBox.scaled (point i) Y β) :=
      (integral_finset_sum univ (fun i _ => hf' i)).symm
    _ = _ := by
      apply integral_congr_ae
      refine Eventually.of_forall fun β => ?_
      dsimp only
      rw [Fintype.sum_sigma]
      exact sum_congr rfl fun q _ => sum_coe_sort _ (fun θ => f (TorusBox.scaled θ Y β))

/-- The sole scale condition holds eventually, uniformly in the choice of
all nonzero conductors and of the measurable subset. -/
theorem eventual (F : Type) [Field F] [NumberField F] (b : ℝ) :
    ∀ᶠ t : ℕ in atTop, ∀ Y : ℝ, TileScales.height t ≤ Y →
      ∀ (V : Finset (Ideal (𝓞 F))) (hV : ∀ q ∈ V, q ≠ ⊥),
      ∀ U : Set (UnitAddTorus (Axis F)), MeasurableSet U → U ⊆ region hV Y b t →
      ∀ f : UnitAddTorus (Axis F) → ℝ, Continuous f → (∀ α, 0 ≤ f α) →
      (Y ^ Fintype.card (Axis F)) * (∫ α in U, f α ∂prob (Axis F)) ≤
        ∫ β in CenterIntegral.box (Axis F) b t, ∑ q : ↥V,
          ∑ θ ∈ finiteCenters (hV q.val q.property), f (TorusBox.scaled θ Y β) := by
  filter_upwards [TorusSeparation.gap 0 b] with t ht Y hy V hV
  have hY : 0 < Y := lt_of_lt_of_le (exp_pos _) hy
  have hs : 2*exp (b*t) < Y := by simpa using ht.trans_le hy
  exact integral hV hY hs

end UnionBound
#print axioms UnionBound.cover
#print axioms UnionBound.integral
#print axioms UnionBound.eventual
