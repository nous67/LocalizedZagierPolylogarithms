import PhysicalValue

/-!
# Uniform mass of the physical main term

The first block has modulus at most one, and the other two have bounded
total spectral energy. The physical main term is therefore uniformly
bounded even for coupled tests with no common Lipschitz bound.
-/

noncomputable section
open NumberField Finset Filter MeasureTheory WeightFive.FourierCount
open scoped Classical
namespace MainMass
open MainData GlobalSieve CenterFamily TileScales ShiftedMain

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 220000

variable {F : Type} [Field F] [NumberField F] {C : Type*} [Fintype C]
  {P : Family (Axis F) C} {S : C → Finset (𝓞 F)}
  {k l m : ℕ} {X L : ℝ} {d : Coeff F}

/-- The constant depends only on the arithmetic series and two
spectral energy bounds. -/
theorem uniform (F : Type) [Field F] [NumberField F] (P : Family (Axis F) C)
    {S : ℕ → C → Finset (𝓞 F)} {w : ℕ → C → 𝓞 F → ℝ}
    (h : ∀ i : C, ∀ y ∈ P.Z i, ∀ v, mixedEmbedding.normAtPlace v (TileApprox.chart F y) ≠ 0)
    (hg : FrozenLaws.Good F P S w) (d : Coeff F) (k l m : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ t : ℕ in atTop, ∀ {X L : ℝ} (e : Choice d (S t) X)
      (x : Test F P k (e.B ∪ e.D) L)
      (y : Test F P l (e.A ∪ e.D) L)
      (z : Test F P m (e.A ∪ e.B) L), 0 ≤ L →
      ‖PhysicalValue.main (height t) e x y z‖ ≤ M := by
  obtain ⟨hab,hc⟩ := mul_ne_zero_iff.mp d.ne
  obtain ⟨_,hb⟩ := mul_ne_zero_iff.mp hab
  obtain ⟨_,E₂,_,_,hE₂,_,hy⟩ := MeanBounds.uniform F P h hg hb l
  obtain ⟨_,E₃,_,_,hE₃,_,hz⟩ := MeanBounds.uniform F P h hg hc m
  refine ⟨(E₂ + E₃) * ‖series d‖,by positivity,?_⟩
  filter_upwards [hy,hz,PhysicalValue.uniform F P h hg d k l m]
    with t h₂ h₃ hv X L e x y z hL
  have uy := h₂ e.B e.u (fun j hj => e.retained j (mem_union_left _ (mem_union_right _ hj))) y hL
  have uz := h₃ e.D e.u (fun j hj => e.retained j (mem_union_right _ hj)) z hL
  let f := mean (height t) e.A.card (freeze d.a e.A e.u) x
  let g := mean (height t) e.B.card (freeze d.b e.B e.u) y
  let r := mean (height t) e.D.card (freeze d.c e.D e.u) z
  have hp (β) : ‖f β * g β * r β‖ ≤ ‖g β‖^2 + ‖r β‖^2 := by
    simpa only [one_mul] using TripleTail.product (b := g β) (c := r β)
      (TargetIntegral.mean_norm (height t) e.A.card (freeze d.a e.A e.u) x β)
  have hcont : Continuous (fun β => f β * g β * r β) :=
    ((TargetIntegral.mean_cont _ _ _ x).mul
      (TargetIntegral.mean_cont _ _ _ y)).mul (TargetIntegral.mean_cont _ _ _ z)
  have hi : Integrable (fun β => f β * g β * r β) :=
    (uy.1.add uz.1).mono' hcont.aestronglyMeasurable (ae_of_all _ hp)
  rw [← hv e x y z hL]
  unfold target
  rw [integral_mul_const,norm_mul]
  refine mul_le_mul_of_nonneg_right ((norm_integral_le_integral_norm _).trans ?_) (norm_nonneg _)
  refine (integral_mono hi.norm (uy.1.add uz.1) hp).trans ?_
  exact (integral_add uy.1 uz.1).le.trans (add_le_add uy.2.1 uz.2.1)

open scoped ComplexOrder

theorem series_pos (d : Coeff F) : 0 < series d :=
  Complex.zero_lt_real.mpr (LocalEuler.singular_series F d.ne d.ab d.ac d.bc d.two).1

private theorem tail_support {T : Finset C} (x : Test F P k T L) :
    ∀ᵐ u ∂Measure.pi (fun j => P.μ (x.j j)), ∀ j, u j ∈ P.Z (x.j j) := by
  letI hμ (i) : IsProbabilityMeasure (P.μ i) := P.prob _
  rw [ae_all_iff]
  exact fun j => (Measure.quasiMeasurePreserving_eval (fun r => P.μ (x.j r)) j).ae
    (GridIntegral.ae_support P _)

private theorem density_nonneg {T : Finset C} (x : Test F P k T L)
    (hx : ∀ u, (∀ j, u j ∈ P.Z (BlockIntegral.label x.i x.j j)) → 0 ≤ x.Z u)
    {u : Fin k → Axis F → ℝ} (hu : ∀ j, u j ∈ P.Z (x.j j))
    (v : EuclideanSpace ℝ (Axis F)) :
    0 ≤ HeadTransform.density x u v := by
  by_cases hv : WithLp.ofLp v ∈ P.Z x.i
  · unfold HeadTransform.density WeightedDensity.value
    apply mul_nonneg (Complex.zero_le_real.mpr (WeightedDensity.nonneg _ _ _))
    apply hx
    rintro (_|j)
    · exact hv
    · exact hu j
  · rw [HeadTransform.density,WeightedDensity.off x u hv]

theorem nonneg (H : ℝ) (e : Choice d S X)
    (x : Test F P k (e.B ∪ e.D) L)
    (y : Test F P l (e.A ∪ e.D) L)
    (z : Test F P m (e.A ∪ e.B) L)
    (hx : ∀ u, (∀ j, u j ∈ P.Z (BlockIntegral.label x.i x.j j)) → 0 ≤ x.Z u)
    (hy : ∀ u, (∀ j, u j ∈ P.Z (BlockIntegral.label y.i y.j j)) → 0 ≤ y.Z u)
    (hz : ∀ u, (∀ j, u j ∈ P.Z (BlockIntegral.label z.i z.j j)) → 0 ≤ z.Z u) :
    0 ≤ PhysicalValue.main H e x y z := by
  unfold PhysicalValue.main
  refine mul_nonneg ?_ (series_pos d).le
  apply integral_nonneg_of_ae
  filter_upwards [tail_support x] with u hu
  apply integral_nonneg_of_ae
  filter_upwards [tail_support y] with v hv
  apply integral_nonneg_of_ae
  filter_upwards [tail_support z] with w hw
  unfold SliceValue.value SliceValue.physical
  refine smul_nonneg (inv_nonneg.mpr (abs_nonneg _)) ?_
  exact integral_nonneg fun i => integral_nonneg fun j =>
    mul_nonneg (mul_nonneg (density_nonneg x hx hu i) (density_nonneg y hy hv j))
      (density_nonneg z hz hw _)

/-- In particular the real mass is nonnegative for the constant test. -/
theorem one_re (H : ℝ) (e : Choice d S X)
    (x : Test F P k (e.B ∪ e.D) L)
    (y : Test F P l (e.A ∪ e.D) L)
    (z : Test F P m (e.A ∪ e.B) L)
    (hx : ∀ u, x.Z u = 1) (hy : ∀ u, y.Z u = 1) (hz : ∀ u, z.Z u = 1) :
    0 ≤ (PhysicalValue.main H e x y z).re :=
  (Complex.nonneg_iff.mp (nonneg H e x y z (fun u _ => by rw [hx]; exact zero_le_one)
    (fun u _ => by rw [hy]; exact zero_le_one) (fun u _ => by rw [hz]; exact zero_le_one))).1

end MainMass
#print axioms MainMass.uniform
#print axioms MainMass.series_pos
#print axioms MainMass.nonneg
#print axioms MainMass.one_re
