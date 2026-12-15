import Mathlib

/-!
# Integrated energies on arcs under a finite covering

Translation by elements of the kernel counts the preimages on a restricted
set. Averaging these translates gives the inverse degree of the covering
without a choice of local coordinates or a Jacobian hypothesis.
-/

open MeasureTheory
open scoped Classical

namespace ArcTransport

variable {G : Type*} [AddCommGroup G] {φ : G →+ G} [Fintype φ.ker]

/-- A fibre of the restriction to S, written in coordinates based at x. -/
noncomputable def hits (φ : G →+ G) [Fintype φ.ker] (S : Set G) (x : G) : Finset φ.ker :=
  Finset.univ.filter fun k => (k : G) + x ∈ S

theorem mem_hits {S : Set G} {x : G} {k : φ.ker} :
    k ∈ hits φ S x ↔ (k : G) + x ∈ S := by simp [hits]

omit [Fintype φ.ker] in
theorem map_shift (k : φ.ker) (x : G) : φ ((k : G) + x) = φ x := by
  rw [map_add, AddMonoidHom.mem_ker.mp k.property, zero_add]

/-- Each arc contributes at most once to a given fibre. All contributing
arcs must lie over one packet since the target packets are disjoint. -/
theorem hits_le {ι κ : Type*} [Fintype ι]
    {arc : ι → Set G} {packet : κ → Set G} {label : ι → κ} {D : ℕ}
    (inj : ∀ i, Set.InjOn φ (arc i))
    (maps : ∀ i, Set.MapsTo φ (arc i) (packet (label i)))
    (sep : Pairwise fun i j => Disjoint (packet i) (packet j))
    (mult : ∀ j, (Finset.univ.filter fun i => label i = j).card ≤ D)
    (x : G) : (hits φ (⋃ i, arc i) x).card ≤ D := by
  let s := hits φ (⋃ i, arc i) x
  have exists_arc : ∀ k : s, ∃ i, ((k.val : φ.ker) : G) + x ∈ arc i :=
    fun k => Set.mem_iUnion.mp (mem_hits.mp k.property)
  choose a ha using exists_arc
  have hp (k : s) : φ x ∈ packet (label (a k)) := by
    simpa only [map_shift] using maps (a k) (ha k)
  change s.card ≤ D
  rcases s.eq_empty_or_nonempty with h | ⟨k₀, hk₀⟩
  · simp [h]
  let j := label (a ⟨k₀, hk₀⟩)
  have eq (k : s) : label (a k) = j := by
    by_contra hne
    exact Set.disjoint_left.mp (sep hne) (hp k) (hp ⟨k₀, hk₀⟩)
  refine le_trans ?_ (mult j)
  apply Finset.card_le_card_of_injective (f := fun k : s =>
    ⟨a k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, eq k⟩⟩)
  intro k l hkl
  have e : a k = a l := congrArg Subtype.val hkl
  have e' := inj (a k) (ha k) (e.symm ▸ ha l : ((l.val : φ.ker) : G) + x ∈ arc (a k))
    ((map_shift k.val x).trans (map_shift l.val x).symm)
  exact Subtype.ext (Subtype.ext (add_right_cancel e'))

section Integral

variable [MeasurableSpace G] [MeasurableAdd G] {μ : Measure G}
  [Measure.IsAddLeftInvariant μ]

/-- Change of variables on S with at most D sheets over B. -/
theorem restricted_integral {S B : Set G} {D : ℕ} {f : G → ℝ}
    (hφ : MeasurePreserving φ μ μ) (hS : MeasurableSet S) (hB : MeasurableSet B)
    (maps : Set.MapsTo φ S B) (mult : ∀ x, (hits φ S x).card ≤ D)
    (hf : Integrable f μ) (pos : ∀ y, 0 ≤ f y) :
    (Fintype.card φ.ker : ℝ) * (∫ x in S, f (φ x) ∂μ) ≤
      D * (∫ y in B, f y ∂μ) := by
  let g := S.indicator (f ∘ φ)
  have hg : Integrable g μ := (hφ.integrable_comp_of_integrable hf).indicator hS
  have hi (k : φ.ker) (_ : k ∈ Finset.univ) :
      Integrable (fun x => g ((k : G) + x)) μ :=
    (measurePreserving_add_left μ (k : G)).integrable_comp_of_integrable hg
  have hb := hf.indicator hB
  have eqB : (∫ x, B.indicator f (φ x) ∂μ) = ∫ y in B, f y ∂μ := by
    rw [← integral_map hφ.measurable.aemeasurable
      (show AEStronglyMeasurable (B.indicator f) (μ.map φ) from
        hφ.map_eq.symm ▸ hb.aestronglyMeasurable), hφ.map_eq, integral_indicator hB]
  calc
    _ = ∫ x, ∑ k : φ.ker, g ((k : G) + x) ∂μ := by
      rw [integral_finset_sum _ hi]
      simp only [integral_add_left_eq_self g, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul, g, integral_indicator hS, Function.comp_apply]
    _ ≤ ∫ x, (D : ℝ) * B.indicator f (φ x) ∂μ := by
      apply integral_mono (integrable_finset_sum _ hi)
        ((hφ.integrable_comp_of_integrable hb).const_mul D)
      intro x
      change (∑ k : φ.ker, g ((k : G) + x)) ≤ (D : ℝ) * B.indicator f (φ x)
      have count : (∑ k : φ.ker, g ((k : G) + x)) =
          ((hits φ S x).card : ℝ) * f (φ x) := by
        unfold hits
        rw [← nsmul_eq_mul, ← Finset.sum_const, Finset.sum_filter]
        simp only [g, Set.indicator, Function.comp_apply, map_shift]
      rw [count]
      by_cases hx : φ x ∈ B
      · rw [Set.indicator_of_mem hx]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast mult x) (pos _)
      · have hem : hits φ S x = ∅ := by
          apply Finset.eq_empty_iff_forall_notMem.mpr
          intro k hk
          exact hx ((map_shift k x) ▸ maps (mem_hits.mp hk))
        simp [hem, hx]
    _ = _ := by rw [integral_const_mul, eqB]

end Integral

section Haar

variable [TopologicalSpace G] [IsTopologicalAddGroup G] [CompactSpace G]
    [MeasurableSpace G] [BorelSpace G]
    {μ : Measure G} [Measure.IsAddHaarMeasure μ]
    {ι κ : Type*} [Fintype ι] [Fintype κ]
    {arc : ι → Set G} {packet : κ → Set G} {label : ι → κ} {D : ℕ}

/-- Local form for the exceptional conductors. The packets may include
centres not hit by any source arc. Source arcs need not be disjoint. -/
theorem packet_energy (hc : Continuous φ) (hs : Function.Surjective φ)
    (ha : ∀ i, MeasurableSet (arc i)) (hp : ∀ j, MeasurableSet (packet j))
    (inj : ∀ i, Set.InjOn φ (arc i))
    (maps : ∀ i, Set.MapsTo φ (arc i) (packet (label i)))
    (sep : Pairwise fun i j => Disjoint (packet i) (packet j))
    (mult : ∀ j, (Finset.univ.filter fun i => label i = j).card ≤ D)
    (T : C(G, ℂ)) :
    (∫ x in ⋃ i, arc i, ‖T (φ x)‖ ^ 2 ∂μ) ≤
      (D : ℝ) / Fintype.card φ.ker * ∑ j, ∫ y in packet j, ‖T y‖ ^ 2 ∂μ := by
  have ht : Integrable (fun y => ‖T y‖ ^ 2) μ :=
    (T.continuous.norm.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hf : Set.MapsTo φ (⋃ i, arc i) (⋃ j, packet j) := by
    intro x hx
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
    exact Set.mem_iUnion.mpr ⟨label i, maps i hi⟩
  have cover : MeasurePreserving φ μ μ := AddMonoidHom.measurePreserving hc hs rfl
  have h := restricted_integral cover (MeasurableSet.iUnion ha) (MeasurableSet.iUnion hp)
    hf (hits_le inj maps sep mult) ht (fun _ => sq_nonneg _)
  rw [integral_iUnion_fintype hp sep (fun _ => ht.integrableOn)] at h
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity), mul_comm]
  exact h

/-- Global form for orthonormal continuous frequencies. The Fourier
polynomial is formed as a sum of continuous maps. -/
theorem packet_parseval (hc : Continuous φ) (hs : Function.Surjective φ)
    (ha : ∀ i, MeasurableSet (arc i)) (hp : ∀ j, MeasurableSet (packet j))
    (inj : ∀ i, Set.InjOn φ (arc i))
    (maps : ∀ i, Set.MapsTo φ (arc i) (packet (label i)))
    (sep : Pairwise fun i j => Disjoint (packet i) (packet j))
    (mult : ∀ j, (Finset.univ.filter fun i => label i = j).card ≤ D)
    {U : Type*} [Fintype U] (χ : U → C(G, ℂ)) (a : U → ℂ)
    (orth : Orthonormal ℂ fun u => ContinuousMap.toLp 2 μ ℂ (χ u)) :
    (∫ x in ⋃ i, arc i, ‖(∑ u, a u • χ u) (φ x)‖ ^ 2 ∂μ) ≤
      (D : ℝ) / Fintype.card φ.ker * ∑ u, ‖a u‖ ^ 2 := by
  let T := ∑ u, a u • χ u
  have ht : Integrable (fun y => ‖T y‖ ^ 2) μ :=
    (T.continuous.norm.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have parseval : (∫ y, ‖T y‖ ^ 2 ∂μ) = ∑ u, ‖a u‖ ^ 2 := by
    apply Complex.ofReal_injective
    rw [← integral_complex_ofReal]
    simp only [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, Complex.ofReal_sum]
    rw [← ContinuousMap.inner_toLp μ T T]
    unfold T
    simp only [map_sum, map_smul]
    rw [orth.inner_sum a a Finset.univ]
    exact Finset.sum_congr rfl (fun _ _ => mul_comm _ _)
  refine (packet_energy (μ := μ) hc hs ha hp inj maps sep mult T).trans ?_
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [← integral_iUnion_fintype hp sep (fun _ => ht.integrableOn), ← parseval]
  exact setIntegral_le_integral ht (Filter.Eventually.of_forall fun _ => sq_nonneg _)

end Haar

/-- If the difference of two centres in a fibre lies in a finite subgroup
H, subtracting one fixed centre embeds the fibre into H. -/
theorem centre_multiplicity {ι κ : Type*} [Fintype ι]
    {θ : ι → G} {label : ι → κ} (H : AddSubgroup G) [Fintype H]
    (distinct : Function.Injective θ)
    (collision : ∀ i j, label i = label j → θ i - θ j ∈ H) (j : κ) :
    (Finset.univ.filter fun i => label i = j).card ≤ Fintype.card H := by
  let s := Finset.univ.filter fun i => label i = j
  change s.card ≤ Fintype.card H
  rcases s.eq_empty_or_nonempty with hs | ⟨i₀, hi₀⟩
  · simp [hs]
  have inH (i : s) : θ i.val - θ i₀ ∈ H :=
    collision _ _ ((Finset.mem_filter.mp i.property).2.trans (Finset.mem_filter.mp hi₀).2.symm)
  rw [← Fintype.card_coe]
  apply Fintype.card_le_of_injective (fun i : s => (⟨θ i.val - θ i₀, inH i⟩ : H))
  intro i k h
  have eq : θ i.val - θ i₀ = θ k.val - θ i₀ := congrArg Subtype.val h
  exact Subtype.ext (distinct (by simpa using congrArg (fun x => x + θ i₀) eq))

section Balls

variable {X : Type*} [NormedAddCommGroup X] {ψ : X →+ X} {r : ℝ}

/-- Small source balls admit only one sheet of the covering. -/
theorem injOn_ball (gap : ∀ x ∈ ψ.ker, x ≠ 0 → r + r < ‖x‖) (θ : X) :
    Set.InjOn ψ (Metric.closedBall θ r) := by
  intro x hx y hy hxy
  by_contra h
  have hk : x - y ∈ ψ.ker := AddMonoidHom.mem_ker.mpr (by rw [map_sub, hxy, sub_self])
  apply (gap _ hk (sub_ne_zero.mpr h)).not_ge
  rw [← dist_eq_norm]
  exact (dist_triangle_right x y θ).trans
    (add_le_add (Metric.mem_closedBall.mp hx) (Metric.mem_closedBall.mp hy))

/-- The integrated estimate for closed arcs. The hypotheses use only a
kernel gap, an image-radius bound, separation of distinct target centres,
and the subgroup controlling collisions of the original centres. -/
theorem ball_parseval [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    {μ : Measure X} [Measure.IsAddHaarMeasure μ] [Fintype ψ.ker]
    (hc : Continuous ψ) (hs : Function.Surjective ψ)
    {ι κ : Type*} [Fintype ι] [Fintype κ] {θ : ι → X} {η : κ → X} {label : ι → κ}
    (H : AddSubgroup X) [Fintype H] (distinct : Function.Injective θ)
    (collision : ∀ i j, label i = label j → θ i - θ j ∈ H)
    (centres : ∀ i, ψ (θ i) = η (label i))
    (gap : ∀ x ∈ ψ.ker, x ≠ 0 → r + r < ‖x‖)
    {R : ℝ} (radius : ∀ x, ‖x‖ ≤ r → ‖ψ x‖ ≤ R)
    (sep : Pairwise fun j k => R + R < dist (η j) (η k))
    {U : Type*} [Fintype U] (χ : U → C(X, ℂ)) (a : U → ℂ)
    (orth : Orthonormal ℂ fun u => ContinuousMap.toLp 2 μ ℂ (χ u)) :
    (∫ x in ⋃ i, Metric.closedBall (θ i) r, ‖(∑ u, a u • χ u) (ψ x)‖ ^ 2 ∂μ) ≤
      (Fintype.card H : ℝ) / Fintype.card ψ.ker * ∑ u, ‖a u‖ ^ 2 := by
  refine packet_parseval (packet := fun j => Metric.closedBall (η j) R)
    hc hs (fun _ => measurableSet_closedBall) (fun _ => measurableSet_closedBall)
    (fun i => injOn_ball gap (θ i)) ?_
    (fun _ _ h => Metric.closedBall_disjoint_closedBall (sep h))
    (centre_multiplicity H distinct collision) χ a orth
  intro i x hx
  rw [Metric.mem_closedBall, ← centres, dist_eq_norm, ← map_sub]
  exact radius _ (by rwa [← dist_eq_norm, ← Metric.mem_closedBall])

end Balls


noncomputable section Torus

open UnitAddTorus

local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

variable {d : Type*} [Fintype d]

/-- The orthonormality input to the arc estimate is automatic for distinct
integer frequencies on the product of circles with Haar probability. -/
theorem torus_orthonormal {U : Type*} (n : U → d → ℤ) (hn : Function.Injective n) :
    Orthonormal ℂ fun u => ContinuousMap.toLp 2 volume ℂ (mFourier (n u)) :=
  orthonormal_mFourier.comp n hn

end Torus

end ArcTransport
