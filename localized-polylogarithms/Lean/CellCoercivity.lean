import Coercivity
import MarginalControl

/-!
# Continuous restriction from one-coordinate projections

Average one coordinate within the cells of a finite partition. After
freezing the marginal in that coordinate, every mixed integral is zero.
The actual mixed term is bounded by the oscillation of the marginal
times half the number of components times the total squared norm.
The lower bound on the complementary projection follows from the
lower-dimensional slice bound by Fubini. No compactness of the
restriction operator is required.
-/
noncomputable section
open MeasureTheory Filter Finset MarginalControl
open scoped Topology
namespace CellCoercivity

section Cancellation
variable {X Y A : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [Fintype A] {μ : Measure X} {ν : Measure Y}

def mean (μ : Measure X) (c : X → A) (f : X → ℝ) (a : A) : ℝ :=
  (∫ x in c ⁻¹' {a}, f x ∂μ) / μ.real (c ⁻¹' {a})

variable [IsFiniteMeasure μ]

omit [Fintype A] in
/-- The average is defined separately in each cell, with the other
coordinates held fixed. -/
theorem centered_cell (c : X → A) (a : A) (f : X → ℝ)
    (hp : 0 < μ.real (c ⁻¹' {a})) (hf : Integrable f μ) :
    (∫ x in c ⁻¹' {a}, f x - mean μ c f a ∂μ) = 0 := by
  rw [integral_sub hf.integrableOn (integrable_const _), setIntegral_const,
    smul_eq_mul, mean, mul_div_cancel₀ _ hp.ne', sub_self]

/-- An arbitrary cell-constant multiplier can be included. -/
theorem cancel (c : X → A) (hc : ∀ a, MeasurableSet (c ⁻¹' {a}))
    (hp : ∀ a, 0 < μ.real (c ⁻¹' {a})) (f : X → ℝ) (hf : Integrable f μ) (u : A → ℝ) :
    (∫ x, u (c x) * (f x - mean μ c f (c x)) ∂μ) = 0 := by
  classical
  let g := fun a : A =>
    (c ⁻¹' {a}).indicator (fun x => u a * (f x - mean μ c f a))
  have he : (fun x => u (c x) * (f x - mean μ c f (c x))) = fun x => ∑ a, g a x := by
    funext x
    rw [sum_eq_single (c x)]
    · simp [g]
    · intro b _ hb
      simp [g, Ne.symm hb]
    · simp
  have hg (a : A) : Integrable (g a) μ :=
    ((hf.sub (integrable_const _)).const_mul _).indicator (hc a)
  rw [he, integral_finset_sum univ (fun a _ => hg a)]
  apply sum_eq_zero
  intro a _
  unfold g
  rw [integral_indicator (hc a), integral_const_mul, centered_cell c a f (hp a) hf, mul_zero]

variable [IsFiniteMeasure ν]

/-- Arbitrary measurable dependence on the other coordinates is allowed.
The equality of the integrands need only hold almost everywhere. -/
theorem cancel_prod (c : X → A) (hc : ∀ a, MeasurableSet (c ⁻¹' {a}))
    (hp : ∀ a, 0 < μ.real (c ⁻¹' {a})) (f : Y × X → ℝ) (hf : Integrable f (ν.prod μ))
    (u : Y → A → ℝ) (w : Y × X → ℝ) (hw : Integrable w (ν.prod μ))
    (he : ∀ᵐ z ∂ν.prod μ,
      w z = u z.1 (c z.2) * (f z - mean μ c (fun x => f (z.1,x)) (c z.2))) :
    (∫ z, w z ∂ν.prod μ) = 0 := by
  rw [integral_prod w hw]
  apply integral_eq_zero_of_ae
  filter_upwards [hf.prod_right_ae, Measure.ae_ae_of_ae_prod he] with y hy ey
  exact (integral_congr_ae ey).trans (cancel c hc hp (fun x => f (y,x)) hy (u y))

end Cancellation

variable {I : Type*} [Fintype I]

def bilinear (K : I → I → ℝ) (u v : I → ℝ) : ℝ :=
  ∑ i, ∑ j, K i j * (u i * v j)

theorem pointwise (K H : I → I → ℝ) (u v : I → ℝ)
    {δ : ℝ} (hδ : 0 ≤ δ) (hd : ∀ i j, |K i j - H i j| ≤ δ) :
    |bilinear K u v - bilinear H u v| ≤
    ((Fintype.card I : ℝ) * δ / 2) * (sizeSq u + sizeSq v) := by
  unfold bilinear
  rw [← sum_sub_distrib]
  calc
    _ ≤ ∑ i, ∑ j, (δ/2) * (u i ^ 2 + v j ^ 2) := by
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
      rw [← sum_sub_distrib]
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_)
      rw [← sub_mul, abs_mul, abs_mul]
      apply (mul_le_mul_of_nonneg_right (hd i j) (by positivity : 0 ≤ |u i| * |v j|)).trans
      have h : |u i| * |v j| ≤ (u i ^ 2 + v j ^ 2)/2 := by
        nlinarith [sq_nonneg (|u i| - |v j|),sq_abs (u i),sq_abs (v j)]
      exact (mul_le_mul_of_nonneg_left h hδ).trans_eq (by ring)
    _ = _ := by
      simp only [← mul_sum, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, sizeSq]
      ring

section Integrals
variable {X : Type*} [MeasurableSpace X] {μ : Measure X}
  {K H : X → I → I → ℝ} {u v : X → I → ℝ}

omit [Fintype I] in
theorem integrable_term (hu : ∀ i, MemLp (fun z => u z i) 2 μ)
    (hv : ∀ i, MemLp (fun z => v z i) 2 μ)
    (hm : ∀ i j, Measurable (fun z => K z i j))
    {B : ℝ} (hb : ∀ z i j, |K z i j| ≤ B) (i j : I) :
    Integrable (fun z => K z i j * (u z i * v z j)) μ := by
  have h : Integrable (fun z => u z i * v z j) μ :=
    (hu i).integrable_mul (hv j)
  exact h.bdd_mul (hm i j).aestronglyMeasurable
    ⟨B,fun z => by rw [Real.norm_eq_abs]; exact hb z i j⟩

theorem integrable_pair (hu : ∀ i, MemLp (fun z => u z i) 2 μ)
    (hv : ∀ i, MemLp (fun z => v z i) 2 μ)
    (hm : ∀ i j, Measurable (fun z => K z i j))
    {B : ℝ} (hb : ∀ z i j, |K z i j| ≤ B) :
    Integrable (fun z => bilinear (K z) (u z) (v z)) μ :=
  integrable_finset_sum univ fun i _ =>
    integrable_finset_sum univ fun j _ => integrable_term hu hv hm hb i j

theorem integrable_size (hu : ∀ i, MemLp (fun z => u z i) 2 μ) :
    Integrable (fun z => sizeSq (u z)) μ :=
  integrable_finset_sum univ (f := fun i z => u z i ^ 2) fun i _ => (hu i).integrable_sq

theorem discrepancy (hu : ∀ i, MemLp (fun z => u z i) 2 μ)
    (hv : ∀ i, MemLp (fun z => v z i) 2 μ)
    (hk : Integrable (fun z => bilinear (K z) (u z) (v z)) μ)
    (hh : Integrable (fun z => bilinear (H z) (u z) (v z)) μ)
    {δ : ℝ} (hδ : 0 ≤ δ)
    (hd : ∀ᵐ z ∂μ, ∀ i j, |K z i j - H z i j| ≤ δ) :
    |(∫ z, bilinear (K z) (u z) (v z) ∂μ) - (∫ z, bilinear (H z) (u z) (v z) ∂μ)| ≤
      ((Fintype.card I : ℝ) * δ / 2) *
      ((∫ z, sizeSq (u z) ∂μ) + ∫ z, sizeSq (v z) ∂μ) := by
  have hsu := integrable_size hu
  have hsv := integrable_size hv
  rw [← integral_sub hk hh, ← Real.norm_eq_abs, ← integral_add hsu hsv, ← integral_const_mul]
  apply (norm_integral_le_integral_norm _).trans
  apply integral_mono_ae (hk.sub hh).norm ((hsu.add hsv).const_mul _)
  filter_upwards [hd] with z hz
  rw [Real.norm_eq_abs]
  exact pointwise (K z) (H z) (u z) (v z) hδ hz

end Integrals

variable {E G : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup G] [InnerProductSpace ℝ G]

/-- One split of the product into a selected coordinate X and the
remaining coordinates Y. Components can include every centered support
and every test index. The last inequality is the inductive hypothesis
after fixing the selected coordinate. -/
structure Chart (I : Type*) [Fintype I] (T : E →L[ℝ] G) (U : Submodule ℝ E)
    [U.HasOrthogonalProjection] (γ₀ δ : ℝ) where
  X : Type
  Y : Type
  A : Type
  [mx : MeasurableSpace X]
  [my : MeasurableSpace Y]
  [ma : MeasurableSpace A]
  [sa : MeasurableSingletonClass A]
  [fa : Fintype A]
  μ : Measure X
  ν : Measure Y
  [fx : IsFiniteMeasure μ]
  [fy : IsFiniteMeasure ν]
  c : X → A
  rep : A → X
  mc : Measurable c
  pos : ∀ a, 0 < μ.real (c ⁻¹' {a})
  K : Y × X → I → I → ℝ
  B : ℝ
  measurableK : ∀ i j, Measurable (fun z => K z i j)
  bk : ∀ z i j, |K z i j| ≤ B
  osc : ∀ᵐ z ∂ν.prod μ, ∀ i j, |K z i j - K (z.1, rep (c z.2)) i j| ≤ δ
  g : E → Y × X → I → ℝ
  sq : ∀ x i, MemLp (fun z => g x z i) 2 (ν.prod μ)
  energy : ∀ x, (∫ z, sizeSq (g x z) ∂ν.prod μ) = ‖x‖^2
  pairing : ∀ x y, inner ℝ (T x) (T y) =
    ∫ z, bilinear (K z) (g x z) (g y z) ∂ν.prod μ
  low : ∀ x, ∀ᵐ z ∂ν.prod μ, ∀ i,
    g (U.starProjection x) z i = mean μ c (fun r => g x (z.1,r) i) (c z.2)
  sub : ∀ x y, ∀ᵐ z ∂ν.prod μ, ∀ i, g (x-y) z i = g x z i - g y z i
  slices : ∀ x, ∀ᵐ r ∂μ,
    γ₀ * (∫ y, sizeSq (g (x - U.starProjection x) (y,r)) ∂ν) ≤
    ∫ y, quadratic (K (y,r)) (g (x - U.starProjection x) (y,r)) ∂ν

attribute [local instance] Chart.mx Chart.my Chart.ma Chart.sa Chart.fa Chart.fx Chart.fy

namespace Chart
variable {T : E →L[ℝ] G} {U : Submodule ℝ E} [U.HasOrthogonalProjection] {γ₀ δ : ℝ}
  (d : Chart I T U γ₀ δ)

def frozen (z : d.Y × d.X) := d.K (z.1,d.rep (d.c z.2))

theorem mf (i j : I) : Measurable (fun z => d.frozen z i j) :=
  (d.measurableK i j).comp (measurable_fst.prodMk ((measurable_of_finite d.rep).comp
    (d.mc.comp measurable_snd)))

theorem bf (z : d.Y × d.X) (i j : I) : |d.frozen z i j| ≤ d.B :=
  d.bk _ i j

/-- Fubini for the mixed term after freezing the coordinate of the kernel. -/
theorem frozen_zero (x : E) :
    (∫ z, bilinear (d.frozen z) (d.g (x - U.starProjection x) z)
      (d.g (U.starProjection x) z) ∂d.ν.prod d.μ) = 0 := by
  let a := x - U.starProjection x
  let b := U.starProjection x
  let w := fun i j (z : d.Y × d.X) => d.frozen z i j * (d.g a z i * d.g b z j)
  have hw (i j : I) : Integrable (w i j) (d.ν.prod d.μ) :=
    integrable_term (d.sq a) (d.sq b) d.mf d.bf i j
  change (∫ z, ∑ i, ∑ j, w i j z ∂d.ν.prod d.μ) = 0
  rw [integral_finset_sum univ (fun i _ => integrable_finset_sum univ (fun j _ => hw i j))]
  apply sum_eq_zero
  intro i _
  rw [integral_finset_sum univ (fun j _ => hw i j)]
  apply sum_eq_zero
  intro j _
  refine cancel_prod d.c (fun t => d.mc (measurableSet_singleton t)) d.pos
    (fun z => d.g x z i) ((d.sq x i).integrable (by norm_num))
    (fun y t => d.K (y, d.rep t) i j * mean d.μ d.c (fun r => d.g x (y,r) j) t)
    _ (hw i j) ?_
  filter_upwards [d.low x, d.sub x b] with z hl hs
  change d.K (z.1, d.rep (d.c z.2)) i j * (d.g (x-b) z i * d.g b z j) = _
  rw [hs i]
  unfold b
  rw [hl i, hl j]
  ring

include d

/-- Orthogonality halves the loss compared with bounding the high
and low components separately by the original norm. -/
theorem cross (hδ : 0 ≤ δ) (x : E) :
    |inner ℝ (T (x - U.starProjection x)) (T (U.starProjection x))| ≤
      ((Fintype.card I : ℝ) * δ / 2) * ‖x‖ ^ 2 := by
  have h := discrepancy (d.sq (x - U.starProjection x)) (d.sq (U.starProjection x))
    (integrable_pair (d.sq _) (d.sq _) d.measurableK d.bk)
    (integrable_pair (d.sq _) (d.sq _) d.mf d.bf) hδ d.osc
  have he := Submodule.norm_sq_eq_add_norm_sq_starProjection x U
  rw [Submodule.starProjection_orthogonal_val, add_comm] at he
  rw [d.frozen_zero, sub_zero, d.energy, d.energy, ← he] at h
  rw [d.pairing]
  exact h

theorem high (x : E) :
    γ₀ * ‖x - U.starProjection x‖ ^ 2 ≤ ‖T (x - U.starProjection x)‖ ^ 2 := by
  let a := x - U.starProjection x
  have h1 := integrable_size (d.sq a)
  have h2 := integrable_pair (d.sq a) (d.sq a) d.measurableK d.bk
  rw [← d.energy, ← real_inner_self_eq_norm_sq, d.pairing]
  rw [integral_prod_symm _ h1, integral_prod_symm _ h2, ← integral_const_mul]
  exact integral_mono_ae (h1.integral_prod_right.const_mul _) h2.integral_prod_right (d.slices x)
end Chart

/-- A concrete replacement for the two projection estimates in
`Coercivity.from_cross`. The charts may differ for every coordinate. -/
theorem from_cells [CompleteSpace E] (U : ℕ → Submodule ℝ E)
    [∀ i, (U i).HasOrthogonalProjection]
    (comm : ∀ i j x, (U i).starProjection ((U j).starProjection x) =
      (U j).starProjection ((U i).starProjection x))
    (n : ℕ) (T : E →L[ℝ] G) (hinj : Function.Injective T)
    (hrank : FiniteDimensional ℝ (LinearMap.range (Coercivity.chain U n).toLinearMap))
    {γ₀ δ : ℝ} (hγ : 0 < γ₀) (hδ : 0 ≤ δ)
    (gap : 2 * n * Fintype.card I * δ ≤ γ₀)
    (data : ∀ i < n, Chart I T (U i) γ₀ δ) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ x, γ * ‖x‖ ^ 2 ≤ ‖T x‖ ^ 2 := by
  exact Coercivity.from_cross U comm n T hinj hrank (ε := (Fintype.card I : ℝ) * δ / 2)
    hγ (by linarith only [gap]) (fun i hi => (data i hi).high) (fun i hi => (data i hi).cross hδ)

section Noncommuting
open Coercivity
variable (U : ℕ → Submodule ℝ E) [∀ i, (U i).HasOrthogonalProjection]

private theorem step (V : Submodule ℝ E) [V.HasOrthogonalProjection] (x y : E) :
    4 * inner ℝ x (y - V.starProjection y) ≤
      4 * ‖x - V.starProjection x‖^2 + (‖y‖^2 - ‖V.starProjection y‖^2) := by
  have eq : inner ℝ (x - V.starProjection x) (y - V.starProjection y) =
      inner ℝ x (y - V.starProjection y) := by
    rw [inner_sub_left, ← real_inner_comm (V.starProjection x),
      Submodule.starProjection_inner_eq_zero y _ (V.starProjection_apply_mem x), sub_zero]
  have hp := Submodule.norm_sq_eq_add_norm_sq_starProjection y V
  rw [Submodule.starProjection_orthogonal_val] at hp
  rw [← eq]
  have hs := sq_nonneg ‖(2:ℝ) • (x - V.starProjection x) - (y - V.starProjection y)‖
  rw [norm_sub_sq_real, real_inner_smul_left, norm_smul, Real.norm_eq_abs, abs_of_pos
    (show (0:ℝ) < 2 by norm_num)] at hs
  linarith only [hp, hs]

/-- The loss bound for successive orthogonal projections still holds
with factor four when commutativity is dropped. -/
theorem union_bound (n : ℕ) (x : E) :
    ‖x‖^2 ≤ ‖chain U n x‖^2 + 4 * ∑ i ∈ range n, ‖x - (U i).starProjection x‖^2 := by
  have aux (k : ℕ) :
      4 * inner ℝ x (x - chain U k x) ≤
        4 * (∑ i ∈ range k, ‖x - (U i).starProjection x‖^2) +
        (‖x‖^2 - ‖chain U k x‖^2) := by
    induction k with
    | zero => simp [chain]
    | succ k ih =>
      rw [sum_range_succ, chain, ContinuousLinearMap.comp_apply]
      have h := step (U k) x (chain U k x)
      rw [inner_sub_right] at ih h ⊢
      linarith only [ih, h]
  have h := aux n
  rw [inner_sub_right, real_inner_self_eq_norm_sq] at h
  linarith only [h, norm_sub_sq_real x (chain U n x), sq_nonneg ‖x - chain U n x‖]

/-- Unlike the variant with commuting projections, the only geometric
condition on their product here is finite-dimensional range. -/
theorem from_general_cells [CompleteSpace E]
    (n : ℕ) (T : E →L[ℝ] G) (hinj : Function.Injective T)
    (hrank : FiniteDimensional ℝ (LinearMap.range (chain U n).toLinearMap))
    {γ₀ δ : ℝ} (hγ : 0 < γ₀) (hδ : 0 ≤ δ)
    (gap : 8 * n * Fintype.card I * δ ≤ γ₀)
    (data : ∀ i < n, Chart I T (U i) γ₀ δ) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ x, γ * ‖x‖ ^ 2 ≤ ‖T x‖ ^ 2 := by
  have he (x : E) :
      ‖x‖ ^ 2 ≤ 2 * ‖chain U n x‖ ^ 2 + (8*n/γ₀) * ‖T x‖ ^ 2 := by
    have htail (i : ℕ) (hi : i < n) :
        γ₀ * ‖x - (U i).starProjection x‖ ^ 2 ≤
        ‖T x‖ ^ 2 + ((Fintype.card I : ℝ) * δ) * ‖x‖ ^ 2 := by
      have hpair := (abs_le.mp ((data i hi).cross hδ x)).1
      have hsum := norm_add_sq_real (T (x - (U i).starProjection x)) (T ((U i).starProjection x))
      rw [← map_add T, sub_add_cancel] at hsum
      linarith only [(data i hi).high x, hsum, hpair, sq_nonneg ‖T ((U i).starProjection x)‖]
    have hs := sum_le_sum (s := range n) fun i hi => htail i (mem_range.mp hi)
    rw [← mul_sum, sum_const, card_range, nsmul_eq_mul] at hs
    rw [div_mul_eq_mul_div, ← sub_le_iff_le_add', le_div_iff₀ hγ]
    linarith only [hs, mul_le_mul_of_nonneg_left (union_bound U n x) hγ.le,
      mul_le_mul_of_nonneg_right gap (sq_nonneg ‖x‖)]
  have hunit : ∃ c : ℝ, 0 < c ∧ ∀ x : E, ‖x‖ = 1 → c ≤ ‖T x‖ := by
    by_contra! hbad
    choose u hu hv using fun m : ℕ => hbad (1 / (m+1 : ℝ)) (by positivity)
    have ht : Tendsto (fun m => T (u m)) atTop (𝓝 0) := by
      apply tendsto_zero_iff_norm_tendsto_zero.mpr
      exact squeeze_zero (fun _ => norm_nonneg _) (fun m => (hv m).le)
        tendsto_one_div_add_atTop_nhds_zero_nat
    exact no_minimizer (chain U n) T (B := 8*n/γ₀) (by positivity)
      he hrank hinj u hu ht
  obtain ⟨c,hc,hunit⟩ := hunit
  refine ⟨c^2, by positivity, ?_⟩
  intro x
  by_cases hx : x = 0
  · simp [hx]
  have hu := hunit ((‖x‖⁻¹ : ℝ) • x) (by simpa using norm_smul_inv_norm (𝕜 := ℝ) hx)
  rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity),
      ← div_eq_inv_mul] at hu
  rw [← mul_pow]
  exact pow_le_pow_left₀ (by positivity) ((le_div_iff₀ (norm_pos_iff.mpr hx)).mp hu) 2

end Noncommuting

section Compact
variable {S Z : Type*} [TopologicalSpace S] [TopologicalSpace Z] [CompactSpace Z]

omit [Fintype I] in
private theorem one_entry (s : S) (K : S → Z → ℝ)
    (hK : Continuous (Function.uncurry K)) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ t in 𝓝 s, ∀ z, |K s z - K t z| ≤ δ := by
  let W := {p : S × Z | |K s p.2 - K p.1 p.2| < δ}
  have ho : IsOpen W :=
    isOpen_lt (((hK.comp (continuous_const (y := s) |>.prodMk continuous_snd)).sub hK).abs)
      continuous_const
  have hs : ({s} : Set S) ×ˢ (Set.univ : Set Z) ⊆ W := by
    rintro ⟨t,z⟩ ⟨(rfl : t = s),_⟩
    simpa [W] using hδ
  obtain ⟨u,v,hu,_,h₁,h₂,h₃⟩ := generalized_tube_lemma isCompact_singleton isCompact_univ ho hs
  filter_upwards [hu.mem_nhds (h₁ (Set.mem_singleton s))] with t ht
  exact fun z => (show |K s z - K t z| < δ from
    h₃ (show (t,z) ∈ u ×ˢ v from ⟨ht, h₂ (Set.mem_univ z)⟩)).le

/-- Joint continuity of the finitely many marginal entries on a compact
product yields a common modulus at each parameter. -/
theorem oscillation (s : S) (K : S → Z → I → I → ℝ)
    (hK : ∀ i j, Continuous (fun p : S × Z => K p.1 p.2 i j)) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ t in 𝓝 s, ∀ z i j, |K s z i j - K t z i j| ≤ δ := by
  have hr : ∀ᶠ t in 𝓝 s, ∀ i j z, |K s z i j - K t z i j| ≤ δ :=
    Filter.eventually_all.mpr fun i => Filter.eventually_all.mpr fun j =>
      one_entry s (fun t z => K t z i j) (hK i j) hδ
  filter_upwards [hr] with t ht using fun z i j => ht i j z

/-- Choose a finite measurable partition with positive cell masses and
small kernel oscillation. The same partition works for every value of
the remaining coordinates, including compact frozen parameters. -/
theorem partition {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] (K : X → Z → I → I → ℝ)
    (hK : ∀ i j, Continuous (fun p : X × Z => K p.1 p.2 i j)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (n : ℕ) (c : X → Fin n) (rep : Fin n → X),
      Measurable c ∧ (∀ a, 0 < μ.real (c ⁻¹' {a})) ∧ (∀ a, c (rep a) = a) ∧
      ∀ᵐ x ∂μ, ∀ z i j, |K x z i j - K (rep (c x)) z i j| ≤ δ := by
  classical
  have openCover (x : X) : ∃ V : Set X, IsOpen V ∧ x ∈ V ∧
      ∀ t ∈ V, ∀ z i j, |K x z i j - K t z i j| ≤ δ/2 := by
    have h := oscillation x K hK (half_pos hδ)
    obtain ⟨V,hV,ho,hx⟩ := mem_nhds_iff.mp h
    exact ⟨V,ho,hx,fun _ ht => hV ht⟩
  choose V ho hx hv using openCover
  obtain ⟨u,hu⟩ := isCompact_univ.elim_finite_subcover V ho
    (fun x _ => Set.mem_iUnion.mpr ⟨x,hx x⟩)
  let code (x : X) := univ.filter (fun i : u => x ∈ V i)
  have hmeas (b : Finset u) : MeasurableSet {x | code x = b} := by
    have eq : {x | code x = b} = ⋂ i : u, {x | x ∈ V i ↔ i ∈ b} := by
      ext x
      simp only [Set.mem_setOf_eq,Set.mem_iInter]
      simp [code,Finset.ext_iff]
    rw [eq]
    refine MeasurableSet.iInter fun i => ?_
    by_cases h : i ∈ b
    · simpa [h] using (ho i).measurableSet
    · simpa only [h, iff_false] using (ho i).measurableSet.compl
  have small (x y : X) (h : code x = code y) (z : Z) (i j : I) :
      |K x z i j - K y z i j| ≤ δ := by
    obtain ⟨w,hw⟩ := Set.mem_iUnion.mp (hu (Set.mem_univ x))
    obtain ⟨hw',hxw⟩ := Set.mem_iUnion.mp hw
    have hvx : (⟨w,hw'⟩ : u) ∈ code x := mem_filter.mpr ⟨mem_univ _,hxw⟩
    rw [h] at hvx
    have hyw : y ∈ V w := (mem_filter.mp hvx).2
    have ht := abs_sub_le (K x z i j) (K w z i j) (K y z i j)
    rw [abs_sub_comm (K x z i j) (K w z i j)] at ht
    linarith only [ht, hv w x hxw z i j, hv w y hyw z i j]
  let A := {b : Finset u // 0 < μ.real {x | code x = b}}
  have hpos : ∀ᵐ x ∂μ, 0 < μ.real {y | code y = code x} := by
    have aux : ∀ᵐ x ∂μ, ∀ b : Finset u, code x = b → 0 < μ.real {y | code y = b} := by
      rw [ae_all_iff]
      intro b
      by_cases hb : μ {y | code y = b} = 0
      · have hne : ∀ᵐ x ∂μ, code x ≠ b := by simpa [ae_iff] using hb
        filter_upwards [hne] with x h using fun e => (h e).elim
      · exact Eventually.of_forall fun x _ =>
          ENNReal.toReal_pos hb (measure_ne_top _ _)
    filter_upwards [aux] with x h using h _ rfl
  obtain ⟨x₀,h₀⟩ := hpos.exists
  let a₀ : A := ⟨code x₀,h₀⟩
  let pick (b : Finset u) : A :=
    if h : 0 < μ.real {y | code y = b} then ⟨b,h⟩ else a₀
  have hpick (a : A) : pick a.val = a := dif_pos a.property
  let e := Fintype.equivFin A
  let c : X → Fin (Fintype.card A) := fun x => e (pick (code x))
  have hc : Measurable c := by
    apply measurable_to_countable'
    intro i
    have eq : c ⁻¹' {i} = ⋃ b : Finset u, ⋃ (_ : e (pick b) = i), {x | code x = b} := by
      ext x
      simp [c]
    rw [eq]
    exact MeasurableSet.iUnion fun b => MeasurableSet.iUnion fun _ => hmeas b
  have hrep (i) : ∃ t, code t = (e.symm i).val :=
    nonempty_of_measureReal_ne_zero (e.symm i).property.ne'
  choose rep hrep using hrep
  refine ⟨_,c,rep,hc,?_,?_,?_⟩
  · intro i
    apply (e.symm i).property.trans_le
    refine measureReal_mono fun x hx => ?_
    change code x = (e.symm i).val at hx
    change e (pick (code x)) = i
    rw [hx,hpick,Equiv.apply_symm_apply]
  · intro i
    unfold c
    rw [hrep,hpick,Equiv.apply_symm_apply]
  · filter_upwards [hpos] with x hx
    refine small x (rep (c x)) ?_
    rw [hrep]
    unfold c
    rw [Equiv.symm_apply_apply]
    simp [pick,hx]

/-- Continuous marginals on a compact box act on any square-integrable
component vector without further integrability hypotheses. -/
theorem continuous_integrable [MeasurableSpace Z] [OpensMeasurableSpace Z]
    {μ : Measure Z} (K : Z → I → I → ℝ) (u : Z → I → ℝ)
    (hc : ∀ i j, Continuous (fun z => K z i j))
    (hu : ∀ i, MemLp (fun z => u z i) 2 μ) :
    Integrable (fun z => quadratic (K z) (u z)) μ := by
  unfold quadratic
  refine integrable_finset_sum univ fun i _ => integrable_finset_sum univ fun j _ => ?_
  obtain ⟨C,hC⟩ := isCompact_univ.exists_bound_of_continuousOn (hc i j).continuousOn
  have hm : Integrable (fun z => u z i * u z j) μ := (hu i).integrable_mul (hu j)
  exact hm.bdd_mul (hc i j).measurable.aestronglyMeasurable
    ⟨C, fun z => hC z (Set.mem_univ _)⟩

variable [CompactSpace S] [MeasurableSpace Z]

omit [InnerProductSpace ℝ E] in
/-- A family of lower bounds on different solution surfaces. Only the
common-domain marginal entries need to vary continuously. -/
theorem uniform (μ : Measure Z) (g : E → Z → I → ℝ)
    (hsq : ∀ x i, MemLp (fun z => g x z i) 2 μ)
    (energy : ∀ x, (∫ z, sizeSq (g x z) ∂μ) = ‖x‖^2)
    (K : S → Z → I → I → ℝ)
    (hK : ∀ i j, Continuous (fun p : S × Z => K p.1 p.2 i j))
    (hint : ∀ s x, Integrable (fun z => quadratic (K s z) (g x z)) μ)
    (pos : ∀ s, ∃ γ : ℝ, 0 < γ ∧ ∀ x,
       γ * ‖x‖^2 ≤ ∫ z, quadratic (K s z) (g x z) ∂μ) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ s x,
       γ * ‖x‖^2 ≤ ∫ z, quadratic (K s z) (g x z) ∂μ := by
  classical
  choose b hb hl using pos
  let V (s : S) := {t | ∀ x, b s / 2 * ‖x‖^2 ≤ ∫ z, quadratic (K t z) (g x z) ∂μ}
  have nh (s : S) (_ : s ∈ Set.univ) : V s ∈ 𝓝 s := by
    have hp := hb s
    let m : ℝ := Fintype.card I
    have hm : 0 ≤ m := by unfold m; positivity
    let δ := b s / 2 / (m+1)
    have hd : 0 < δ := by unfold δ; positivity
    have hsmall : (Fintype.card I : ℝ) * δ ≤ b s / 2 := by
      change m * δ ≤ _
      exact (mul_le_mul_of_nonneg_right (show m ≤ m+1 by linarith) hd.le).trans_eq
        (mul_div_cancel₀ _ (by positivity : m+1 ≠ 0))
    apply Filter.eventually_iff.mp
    filter_upwards [oscillation s K hK hd] with t ht
    intro x
    have ha := MarginalControl.discrepancy (g x) (K s) (K t) (hsq x) (hint s x)
      (hint t x) hd.le (Filter.Eventually.of_forall ht)
    rw [energy] at ha
    linarith only [(abs_le.mp ha).2, mul_le_mul_of_nonneg_right hsmall (sq_nonneg ‖x‖), hl s x]
  obtain ⟨u,_,hu⟩ := isCompact_univ.elim_nhds_subcover V nh
  by_cases he : u.Nonempty
  · obtain ⟨s,_,hs⟩ := u.exists_min_image b he
    refine ⟨b s / 2, half_pos (hb s), fun t x => ?_⟩
    obtain ⟨r,hr⟩ := Set.mem_iUnion.mp (hu (Set.mem_univ t))
    obtain ⟨hru,ht⟩ := Set.mem_iUnion.mp hr
    exact (mul_le_mul_of_nonneg_right (by linarith only [hs r hru] : b s/2 ≤ b r/2)
      (sq_nonneg ‖x‖)).trans (ht x)
  · refine ⟨1, one_pos, fun t _ => ?_⟩
    obtain ⟨r,hr⟩ := Set.mem_iUnion.mp (hu (Set.mem_univ t))
    obtain ⟨hru,_⟩ := Set.mem_iUnion.mp hr
    exact (he ⟨r,hru⟩).elim

end Compact

/-- The case with no remaining variable factors. -/
theorem base [FiniteDimensional ℝ E] (T : E →L[ℝ] G) (hinj : Function.Injective T) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ x, γ * ‖x‖ ^ 2 ≤ ‖T x‖ ^ 2 := by
  letI : CompleteSpace E := FiniteDimensional.complete ℝ E
  exact Coercivity.coercive (fun _ => ⊥) (by intros; rfl) 0 T hinj (by infer_instance)
    (A := 0) (δ := 0) le_rfl (by norm_num) (fun _ hi => (Nat.not_lt_zero _ hi).elim)


section Joint
variable {Z B : Type*} [MeasurableSpace Z] [Fintype B]

/-- A projection with components constant on a finite joint partition
has finite-dimensional image. Only almost-everywhere component identities
are needed. Positive joint cells make the vector of cell values unique. -/
theorem finite_rank (P : E →L[ℝ] E) (μ : Measure Z) (g : E → Z → I → ℝ)
    (energy : ∀ x, (∫ z, sizeSq (g x z) ∂μ) = ‖x‖^2)
    (add : ∀ x y, ∀ᵐ z ∂μ, g (x+y) z = g x z + g y z)
    (smul : ∀ (r : ℝ) x, ∀ᵐ z ∂μ, g (r • x) z = r • g x z)
    (c : Z → B) (pos : ∀ b, 0 < μ {z | c z = b})
    (joint : ∀ x, ∃ v : B → I → ℝ, ∀ᵐ z ∂μ, g (P x) z = v (c z)) :
    FiniteDimensional ℝ (LinearMap.range P.toLinearMap) := by
  let V := LinearMap.range P.toLinearMap
  have uniq (v w : B → I → ℝ) (h : ∀ᵐ z ∂μ, v (c z) = w (c z)) : v = w := by
    funext b
    by_contra hb
    apply (pos b).not_ge
    rw [ae_iff] at h
    exact (measure_mono (show {z | c z = b} ⊆ {z | ¬v (c z) = w (c z)} from
      fun z hz => by change c z = b at hz; simpa [hz] using hb)).trans_eq h
  have hv (y : V) : ∃ v : B → I → ℝ, ∀ᵐ z ∂μ, g y.val z = v (c z) := by
    obtain ⟨x,hx⟩ := y.property
    rw [← hx]
    exact joint x
  choose v hv using hv
  let L : V →ₗ[ℝ] (B → I → ℝ) :=
    { toFun := v
      map_add' := by
        intro x y
        apply uniq
        filter_upwards [hv (x+y), hv x, hv y, add x.val y.val] with z h hx hy ha
        exact h.symm.trans (ha.trans (congrArg₂ (·+·) hx hy))
      map_smul' := by
        intro r x
        apply uniq
        filter_upwards [hv (r • x), hv x, smul r x.val] with z h hx ha
        exact h.symm.trans (ha.trans (congrArg (r • ·) hx)) }
  apply FiniteDimensional.of_injective L
  intro x y h
  have h0 : v (x-y) = 0 := (map_sub L x y).trans (sub_eq_zero.mpr h)
  suffices hzero : (x-y).val = 0 from sub_eq_zero.mp (Subtype.ext hzero)
  apply norm_eq_zero.mp
  apply sq_eq_zero_iff.mp
  rw [← energy]
  apply integral_eq_zero_of_ae
  filter_upwards [hv (x-y)] with z hz
  rw [hz, h0]
  simp [sizeSq]

variable {S : Type*} [TopologicalSpace S] [CompactSpace S]
    [TopologicalSpace Z] [CompactSpace Z]

/-- One uniform coercivity step. The frozen parameters range over a
compact set. The common marginal kernel identifies the quadratic forms,
while each chart expresses the pairing in product coordinates. -/
theorem uniform_cells [CompleteSpace E] [OpensMeasurableSpace Z]
    (μ : Measure Z) (g : E → Z → I → ℝ)
    (hsq : ∀ x i, MemLp (fun z => g x z i) 2 μ)
    (energy : ∀ x, (∫ z, sizeSq (g x z) ∂μ) = ‖x‖^2)
    (add : ∀ x y, ∀ᵐ z ∂μ, g (x+y) z = g x z + g y z)
    (smul : ∀ (r : ℝ) x, ∀ᵐ z ∂μ, g (r • x) z = r • g x z)
    (K : S → Z → I → I → ℝ)
    (hK : ∀ i j, Continuous (fun p : S × Z => K p.1 p.2 i j))
    {F : S → Type*} [∀ s, NormedAddCommGroup (F s)] [∀ s, InnerProductSpace ℝ (F s)]
    (T : ∀ s : S, E →L[ℝ] F s) (hinj : ∀ s, Function.Injective (T s))
    (identity : ∀ s x, (∫ z, quadratic (K s z) (g x z) ∂μ) = ‖T s x‖^2)
    (U : ℕ → Submodule ℝ E) [∀ i, (U i).HasOrthogonalProjection]
    (n : ℕ) (c : Z → B) (pos : ∀ b, 0 < μ {z | c z = b})
    (joint : ∀ x, ∃ v : B → I → ℝ, ∀ᵐ z ∂μ, g (Coercivity.chain U n x) z = v (c z))
    {γ₀ δ : ℝ} (hγ : 0 < γ₀) (hδ : 0 ≤ δ)
    (gap : 8 * n * Fintype.card I * δ ≤ γ₀)
    (data : ∀ s, ∀ i < n, Chart I (T s) (U i) γ₀ δ) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ s x,
       γ * ‖x‖^2 ≤ ∫ z, quadratic (K s z) (g x z) ∂μ := by
  have hint (s : S) (x : E) : Integrable (fun z => quadratic (K s z) (g x z)) μ :=
    continuous_integrable (K s) (g x)
      (fun i j => (hK i j).comp (continuous_const.prodMk continuous_id)) (hsq x)
  apply uniform μ g hsq energy K hK hint
  have hfin := finite_rank (Coercivity.chain U n) μ g energy add smul c pos joint
  intro s
  simp_rw [identity]
  exact from_general_cells U n (T s) (hinj s) hfin hγ hδ gap (data s)

end Joint
end CellCoercivity
#print axioms CellCoercivity.centered_cell
#print axioms CellCoercivity.cancel_prod
#print axioms CellCoercivity.discrepancy
#print axioms CellCoercivity.Chart.frozen_zero
#print axioms CellCoercivity.Chart.cross
#print axioms CellCoercivity.Chart.high
#print axioms CellCoercivity.from_cells
#print axioms CellCoercivity.oscillation
#print axioms CellCoercivity.uniform
#print axioms CellCoercivity.base
#print axioms CellCoercivity.finite_rank
#print axioms CellCoercivity.uniform_cells
#print axioms CellCoercivity.partition
#print axioms CellCoercivity.continuous_integrable
#print axioms CellCoercivity.union_bound
#print axioms CellCoercivity.from_general_cells
