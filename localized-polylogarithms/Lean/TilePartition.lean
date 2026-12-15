import TileProgression
import TileStatement

/-!
# The integral lattice partition and laws on unions of tiles

All lattice indices are allowed, including negative coordinates. The
oscillation bound below uses the maximum over the complex embeddings.
It applies to arbitrary compactly supported mixtures of tile laws.
-/
noncomputable section
open NumberField Finset TileProgression
open scoped Classical
namespace TilePartition

variable {F : Type*} [Field F] {J : Type*} [Fintype J]
    (b : Module.Basis J ℤ (𝓞 F)) (M : ℕ)

def tile (z : 𝓞 F) := points b ((M : 𝓞 F)*z) M

def index (x : 𝓞 F) : 𝓞 F :=
  b.equivFun.symm (fun i => b.equivFun x i / (M : ℤ))

theorem mem_tile (hM : 0 < M) (x z : 𝓞 F) :
    x ∈ tile b M z ↔ index b M x = z := by
  have hp : (0:ℤ) < M := by exact_mod_cast hM
  rw [tile, mem_points, ← nsmul_eq_mul, map_sub, map_nsmul, index,
    ← b.equivFun.injective.eq_iff, LinearEquiv.apply_symm_apply, funext_iff]
  refine forall_congr' fun i => ?_
  rw [Pi.sub_apply, Pi.smul_apply, nsmul_eq_mul, Int.ediv_eq_iff_of_pos hp,
    mul_comm (b.equivFun z i)]
  omega

theorem unique (hM : 0 < M) (x : 𝓞 F) : ∃! z, x ∈ tile b M z :=
  ⟨index b M x, (mem_tile b M hM _ _).mpr rfl,
    fun z hz => ((mem_tile b M hM x z).mp hz).symm⟩

theorem disjoint (hM : 0 < M) {z t : 𝓞 F} (hne : z ≠ t) :
    Disjoint (tile b M z) (tile b M t) := by
  apply Finset.disjoint_left.mpr
  intro x hx hy
  exact hne (((mem_tile b M hM _ _).mp hx).symm.trans ((mem_tile b M hM _ _).mp hy))

theorem anchor (hM : 0 < M) (z : 𝓞 F) : (M : 𝓞 F) * z ∈ tile b M z := by
  rw [tile, mem_points, sub_self, map_zero]
  simp [hM]

theorem coordinate {z x y : 𝓞 F} (hx : x ∈ tile b M z) (hy : y ∈ tile b M z)
    (i : J) : |b.equivFun (x-y) i| ≤ (M:ℤ) := by
  rw [tile, mem_points] at hx hy
  rw [← sub_sub_sub_cancel_right x y ((M:𝓞 F)*z), map_sub, Pi.sub_apply]
  have := hx i
  have := hy i
  rw [abs_le]
  omega

def width (σ : F →+* ℂ) := ∑ i, ‖σ (algebraMap (𝓞 F) F (b i))‖

theorem distance {z x y : 𝓞 F} (hx : x ∈ tile b M z) (hy : y ∈ tile b M z)
    (σ : F →+* ℂ) : ‖σ (algebraMap (𝓞 F) F x) - σ (algebraMap (𝓞 F) F y)‖ ≤
      (M:ℝ) * width b σ := by
  let g : 𝓞 F →+* ℂ := σ.comp (algebraMap (𝓞 F) F)
  have he (a : 𝓞 F) : g a = ∑ i, b.equivFun a i • g (b i) := by
    conv_lhs => rw [← b.sum_repr a]
    rw [map_sum]
    exact sum_congr rfl fun i _ => map_zsmul g _ _
  change ‖g x - g y‖ ≤ (M:ℝ) * ∑ i, ‖g (b i)‖
  rw [← map_sub, he (x-y), mul_sum]
  refine norm_sum_le_of_le _ fun i _ => ?_
  rw [norm_zsmul ℂ, Complex.norm_intCast]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  exact_mod_cast coordinate b M hx hy i

def scaled (H : ℝ) (x : 𝓞 F) (σ : F →+* ℂ) := σ (algebraMap (𝓞 F) F x) / (H : ℂ)

theorem scaled_distance {H : ℝ} (hH : 0 < H) {z x y : 𝓞 F}
    (hx : x ∈ tile b M z) (hy : y ∈ tile b M z) (σ : F →+* ℂ) :
    ‖scaled H x σ - scaled H y σ‖ ≤ ((M:ℝ) / H) * width b σ := by
  rw [scaled, scaled, ← sub_div, norm_div, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos hH, div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (distance b M hx hy σ) hH.le

open scoped NNReal

/-- A fixed basis-dependent constant independent of the tile or scale. -/
def fullWidth [NumberField F] := ∑ σ : F →+* ℂ, width b σ

theorem scaled_diameter [NumberField F] {H : ℝ} (hH : 0 < H) {z x y : 𝓞 F}
    (hx : x ∈ tile b M z) (hy : y ∈ tile b M z) :
    ‖scaled H x - scaled H y‖ ≤ ((M:ℝ) / H) * fullWidth b := by
  have hw : ∀ σ : F →+* ℂ, 0 ≤ width b σ := fun σ => sum_nonneg fun _ _ => norm_nonneg _
  have hp : 0 ≤ fullWidth b := sum_nonneg fun σ _ => hw σ
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun σ =>
    (scaled_distance b M hH hx hy σ).trans ?_
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact single_le_sum (f := width b) (fun τ _ => hw τ) (mem_univ σ)

variable (T : Finset (𝓞 F)) (p : 𝓞 F → ℝ) (w : 𝓞 F → 𝓞 F → ℝ)

/-- On the union of the retained tiles, multiply the probability of
the tile by its conditional law at the unique index of the point. -/
def mix (x : 𝓞 F) := p (index b M x) * w (index b M x) x

theorem mix_eq (hM : 0 < M) {z x : 𝓞 F} (hx : x ∈ tile b M z) :
    mix b M p w x = p z * w z x := by rw [mix, (mem_tile b M hM _ _).mp hx]

theorem mix_mass (hM : 0 < M) (hp : ∑ z ∈ T, p z = 1)
    (hw : ∀ z ∈ T, ∑ x ∈ tile b M z, w z x = 1) :
    ∑ x ∈ T.biUnion (tile b M), mix b M p w x = 1 := by
  rw [sum_biUnion (fun _ _ _ _ h => disjoint b M hM h)]
  refine Eq.trans (sum_congr rfl fun z hz => ?_) hp
  calc
    _ = ∑ x ∈ tile b M z, p z * w z x :=
      sum_congr rfl fun x hx => mix_eq b M p w hM hx
    _ = p z := by rw [← mul_sum, hw z hz, mul_one]

theorem mix_atoms (hM : 0 < M) {U V : ℝ}
    (hp : ∀ z ∈ T, p z ∈ Set.Icc 0 U)
    (hw : ∀ z ∈ T, ∀ x ∈ tile b M z, w z x ∈ Set.Icc 0 V)
    (x : 𝓞 F) (hx : x ∈ T.biUnion (tile b M)) :
    mix b M p w x ∈ Set.Icc 0 (U * V) := by
  obtain ⟨z,hz,hx⟩ := mem_biUnion.mp hx
  rw [mix_eq b M p w hM hx]
  obtain ⟨a,c⟩ := hp z hz
  obtain ⟨d,e⟩ := hw z hz x hx
  exact ⟨mul_nonneg a d, mul_le_mul c e d (a.trans c)⟩

private theorem approximate {Y : Type*} (s t : Finset Y) (hst : s ⊆ t)
    (a : Y → ℝ) (ha : ∀ x ∈ t, 0 ≤ a x) (ht : ∑ x ∈ t, a x = 1)
    {e δ r : ℝ} (he : 0 ≤ e) (hc : |(∑ x ∈ s, a x) - r| ≤ δ)
    (f : Y → ℂ) (g : ℂ) (hg : ‖g‖ ≤ 1) (hf : ∀ x ∈ s, ‖f x - g‖ ≤ e) :
    ‖(∑ x ∈ s, a x • f x) - r • g‖ ≤ e + δ := by
  have hs : (∑ x ∈ s, a x) ≤ 1 :=
    (sum_le_sum_of_subset_of_nonneg hst (fun x h _ => ha x h)).trans_eq ht
  have hr : ‖(∑ x ∈ s, a x) • g - r • g‖ ≤ δ := by
    rw [← sub_smul, norm_smul, Real.norm_eq_abs]
    exact (mul_le_of_le_one_right (abs_nonneg _) hg).trans hc
  refine (norm_sub_le_norm_sub_add_norm_sub _ ((∑ x ∈ s, a x) • g) _).trans
    (add_le_add ?_ hr)
  rw [sum_smul, ← sum_sub_distrib]
  refine (norm_sum_le _ _).trans ((sum_le_sum (g := fun x => a x * e) ?_).trans ?_)
  · intro x hx
    have h := ha x (hst hx)
    rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_nonneg h]
    exact mul_le_mul_of_nonneg_left (hf x hx) h
  · rw [← sum_mul]
    exact mul_le_of_le_one_left he hs

/-- Pass a uniform local error through an arbitrary probability mixture.
The reference value g may vary with the tile. -/
theorem mix_test (hM : 0 < M) (hp : ∀ z ∈ T, 0 ≤ p z) (hpt : ∑ z ∈ T, p z = 1)
    (hw : ∀ z ∈ T, ∀ x ∈ tile b M z, 0 ≤ w z x)
    (hwt : ∀ z ∈ T, ∑ x ∈ tile b M z, w z x = 1)
    (P : 𝓞 F → Prop) [DecidablePred P] {r δ e : ℝ} (he : 0 ≤ e)
    (hc : ∀ z ∈ T, |(∑ x ∈ tile b M z with P x, w z x) - r| ≤ δ)
    (f g : 𝓞 F → ℂ) (hg : ∀ z ∈ T, ‖g z‖ ≤ 1)
    (hf : ∀ z ∈ T, ∀ x ∈ tile b M z, ‖f x - g z‖ ≤ e) :
    ‖(∑ x ∈ T.biUnion (tile b M) with P x, mix b M p w x • f x) -
      r • (∑ z ∈ T, p z • g z)‖ ≤ e + δ := by
  have hd : (↑T : Set (𝓞 F)).PairwiseDisjoint
      (fun z => (tile b M z).filter P) :=
    fun _ _ _ _ h => Disjoint.mono (filter_subset _ _) (filter_subset _ _) (disjoint b M hM h)
  rw [filter_biUnion, sum_biUnion hd, smul_sum, ← sum_sub_distrib]
  refine (norm_sum_le _ _).trans ((sum_le_sum (g := fun z => p z * (e + δ)) ?_).trans ?_)
  · intro z hz
    have h := approximate ((tile b M z).filter P) (tile b M z) (filter_subset _ _)
      (w z) (hw z hz) (hwt z hz) he (hc z hz) f (g z) (hg z hz)
      (fun x hx => hf z hz x (mem_filter.mp hx).1)
    have ht : (∑ x ∈ tile b M z with P x, mix b M p w x • f x) =
        p z • (∑ x ∈ tile b M z with P x, w z x • f x) := by
      rw [smul_sum]
      exact sum_congr rfl fun x hx => by rw [mix_eq b M p w hM (mem_filter.mp hx).1, mul_smul]
    rw [ht, smul_comm r (p z), ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_nonneg (hp z hz)]
    exact mul_le_mul_of_nonneg_left h (hp z hz)
  · rw [← sum_mul, hpt, one_mul]

/-- Congruence and Lipschitz tests on the actual scaled integral points.
There is no factor counting the tiles. -/
theorem mix_lipschitz [NumberField F] (hM : 0 < M) {H : ℝ} (hH : 0 < H)
    (hp : ∀ z ∈ T, 0 ≤ p z) (hpt : ∑ z ∈ T, p z = 1)
    (hw : ∀ z ∈ T, ∀ x ∈ tile b M z, 0 ≤ w z x)
    (hwt : ∀ z ∈ T, ∑ x ∈ tile b M z, w z x = 1)
    (q : Ideal (𝓞 F)) (v : 𝓞 F ⧸ q) {r δ : ℝ}
    (hc : ∀ z ∈ T, |(∑ x ∈ tile b M z with Ideal.Quotient.mk q x = v, w z x) - r| ≤ δ)
    (f : ((F →+* ℂ) → ℂ) → ℂ) {K : ℝ≥0} (hlip : LipschitzWith K f)
    (hb : ∀ y, ‖f y‖ ≤ 1) :
    ‖(∑ x ∈ T.biUnion (tile b M) with Ideal.Quotient.mk q x = v,
          mix b M p w x • f (scaled H x)) -
        r • (∑ z ∈ T, p z • f (scaled H ((M:𝓞 F)*z)))‖ ≤
      (K : ℝ) * (((M:ℝ)/H) * fullWidth b) + δ := by
  have hu : 0 ≤ fullWidth b :=
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => norm_nonneg _
  refine mix_test b M T p w hM hp hpt hw hwt (fun x => Ideal.Quotient.mk q x = v)
    (by positivity) hc (fun x => f (scaled H x))
    (fun z => f (scaled H ((M:𝓞 F)*z))) (fun _ _ => hb _) ?_
  intro z _ x hx
  exact (hlip.norm_sub_le _ _).trans (mul_le_mul_of_nonneg_left
    (scaled_diameter b M hH hx (anchor b M hM z)) (by positivity))

open MeasureTheory

private theorem renormalize {m a A r N e : ℝ} (hm : m ≤ 1) (ha : a ≤ A)
    (hA : A - a ≤ 1 - m) (hr : r ∈ Set.Icc (0:ℝ) 1)
    (hN : N ∈ Set.Icc (0:ℝ) 1) (h : |m * N - r * a| ≤ e) :
    |N - r * A| ≤ e + (1-m) := by
  have h₁ : r * (A - a) ≤ 1-m :=
    (mul_le_of_le_one_left (sub_nonneg.mpr ha) hr.2).trans hA
  have h₂ := mul_nonneg hr.1 (sub_nonneg.mpr ha)
  have h₃ := mul_nonneg (sub_nonneg.mpr hm) hN.1
  have h₄ := mul_le_of_le_one_right (sub_nonneg.mpr hm) hN.2
  rw [abs_le] at h ⊢
  constructor <;> linarith

/-- Combine the retained cells for an arbitrary measurable test set A.
The exceptional indices B may include every cell touching its boundary.
The cost is the local congruence error, the original mass of exceptional
cells and the discarded mass. No minimum cell mass is needed. -/
theorem rectangle {Y : Type*} [MeasurableSpace Y] (μ : Measure Y) [IsProbabilityMeasure μ]
    (hM : 0 < M) (hp : ∀ z ∈ T, 0 ≤ p z) (hpt : ∑ z ∈ T, p z = 1)
    (hw : ∀ z ∈ T, ∀ x ∈ tile b M z, 0 ≤ w z x)
    (hwt : ∀ z ∈ T, ∑ x ∈ tile b M z, w z x = 1)
    (P R : 𝓞 F → Prop) [DecidablePred P] [DecidablePred R]
    {r δ : ℝ} (hr : r ∈ Set.Icc (0:ℝ) 1) (hδ : 0 ≤ δ)
    (hc : ∀ z ∈ T, |(∑ x ∈ tile b M z with P x, w z x) - r| ≤ δ)
    (S : 𝓞 F → Set Y) (hs : ∀ z ∈ T, MeasurableSet (S z))
    (hd : (↑T : Set (𝓞 F)).PairwiseDisjoint S) (A : Set Y) (hA : MeasurableSet A)
    (B : Finset (𝓞 F))
    (hm : ∀ z ∈ T, μ.real (⋃ t ∈ T, S t) * p z = μ.real (S z))
    (hg : ∀ z ∈ T, z ∉ B → ∀ x ∈ tile b M z, ∀ y ∈ S z, R x ↔ y ∈ A) :
    |(∑ x ∈ T.biUnion (tile b M) with P x ∧ R x, mix b M p w x) - r * μ.real A| ≤
      δ + (∑ z ∈ T with z ∈ B, μ.real (S z)) + (1 - μ.real (⋃ z ∈ T, S z)) := by
  let U := ⋃ z ∈ T, S z
  let V := T.biUnion (tile b M)
  let C := fun z => ∑ x ∈ tile b M z with P x ∧ R x, w z x
  have hu : MeasurableSet U := T.finite_toSet.measurableSet_biUnion hs
  have hu' : μ.real A - μ.real (U ∩ A) ≤ 1 - μ.real U := by
    have hdif := measureReal_mono (μ := μ) (show A \ U ⊆ Uᶜ from fun _ h => h.2)
    rw [measureReal_compl hu, measureReal_univ_eq_one] at hdif
    rw [Set.inter_comm]
    linarith only [hdif, measureReal_inter_add_diff (μ := μ) (s := A) hu]
  have hn : ∀ x ∈ V, 0 ≤ mix b M p w x := by
    intro x hx
    obtain ⟨z,hz,hx⟩ := mem_biUnion.mp hx
    rw [mix_eq b M p w hM hx]
    exact mul_nonneg (hp z hz) (hw z hz x hx)
  apply renormalize measureReal_le_one
    (measureReal_mono (μ := μ) (Set.inter_subset_right (s := U) (t := A))) hu' hr
  · exact ⟨sum_nonneg fun x hx => hn x (mem_filter.mp hx).1,
      (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun x hx _ => hn x hx)).trans_eq
        (mix_mass b M T p w hM hpt hwt)⟩
  have he : (∑ x ∈ T.biUnion (tile b M) with P x ∧ R x, mix b M p w x) =
      ∑ z ∈ T, p z * C z := by
    have hd' : (↑T : Set (𝓞 F)).PairwiseDisjoint
        (fun z => (tile b M z).filter (fun x => P x ∧ R x)) :=
      fun _ _ _ _ h => Disjoint.mono (filter_subset _ _) (filter_subset _ _) (disjoint b M hM h)
    rw [filter_biUnion, sum_biUnion hd']
    refine sum_congr rfl fun z _ => ?_
    rw [show C z = _ from rfl, mul_sum]
    exact sum_congr rfl fun x hx => mix_eq b M p w hM (mem_filter.mp hx).1
  have hi : μ.real (U ∩ A) = ∑ z ∈ T, μ.real (S z ∩ A) := by
    unfold U
    simp only [Set.iUnion_inter]
    exact measureReal_biUnion_finset
      (hd.mono (g := fun z => S z ∩ A) fun z => Set.inter_subset_left)
      (fun z hz => (hs z hz).inter hA)
  rw [he, hi, mul_sum, mul_sum, ← sum_sub_distrib]
  have hsum := measureReal_biUnion_finset (μ := μ) hd hs
  have ht : (∑ z ∈ T, (μ.real (S z) * δ + if z ∈ B then μ.real (S z) else 0)) ≤
      δ + (∑ z ∈ T with z ∈ B, μ.real (S z)) := by
    rw [sum_add_distrib, ← sum_mul, ← hsum, sum_filter]
    exact add_le_add (mul_le_of_le_one_left hδ measureReal_le_one) le_rfl
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum ?_).trans ht)
  intro z hz
  rw [← mul_assoc, hm z hz]
  have hμ : 0 ≤ μ.real (S z) := measureReal_nonneg
  by_cases h : z ∈ B
  · rw [if_pos h]
    have hb : 0 ≤ C z := sum_nonneg fun x hx => hw z hz x (mem_filter.mp hx).1
    have hb' : C z ≤ 1 := (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      (fun x hx _ => hw z hz x hx)).trans_eq (hwt z hz)
    have hv : r * μ.real (S z ∩ A) ≤ μ.real (S z) :=
      (mul_le_of_le_one_left measureReal_nonneg hr.2).trans (measureReal_mono Set.inter_subset_left)
    apply le_trans _ (le_add_of_nonneg_left (mul_nonneg hμ hδ))
    rw [abs_le]
    constructor <;> linarith only [hv, mul_nonneg hμ hb, mul_le_of_le_one_right hμ hb',
      mul_nonneg hr.1 (measureReal_nonneg (μ := μ) (s := S z ∩ A))]
  rw [if_neg h, add_zero]
  have hx₀ := anchor b M hM z
  by_cases hem : S z = ∅
  · simp [hem]
  obtain ⟨y,hy⟩ := Set.nonempty_iff_ne_empty.mpr hem
  by_cases hyA : y ∈ A
  · have hC : C z = ∑ x ∈ tile b M z with P x, w z x := by
      apply sum_congr _ (fun _ _ => rfl)
      ext x
      simp only [mem_filter]
      exact ⟨fun hh => ⟨hh.1,hh.2.1⟩, fun hh =>
        ⟨hh.1,hh.2,(hg z hz h x hh.1 y hy).mpr hyA⟩⟩
    have hR := (hg z hz h _ hx₀ y hy).mpr hyA
    have hsA : S z ⊆ A := fun u hu => (hg z hz h _ hx₀ u hu).mp hR
    rw [hC, Set.inter_eq_self_of_subset_left hsA, mul_comm r, ← mul_sub, abs_mul, abs_of_nonneg hμ]
    exact mul_le_mul_of_nonneg_left (hc z hz) hμ
  · have hC : C z = 0 := by
      apply sum_eq_zero
      intro x hx
      obtain ⟨hx,_,hR⟩ := mem_filter.mp hx
      exact (hyA ((hg z hz h x hx y hy).mp hR)).elim
    have ht : S z ∩ A = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      rintro u ⟨hu,hA'⟩
      exact hyA ((hg z hz h _ hx₀ y hy).mp ((hg z hz h _ hx₀ u hu).mpr hA'))
    rw [hC, ht, measureReal_empty, mul_zero, mul_zero, sub_zero, abs_zero]
    exact mul_nonneg hμ hδ

section Specialization
open TileStatement
variable {K : Type} [Field K] [NumberField K] {C Y : Type*} [MeasurableSpace Y]
    (B₀ : Module.Basis J ℤ (𝓞 K)) (N : ℕ) (T₀ : Finset (𝓞 K))
    (μ : Measure Y) [IsProbabilityMeasure μ] (S : 𝓞 K → Set Y)
    {Z : Finset (𝓞 K)} {W cap X ε : ℝ} {a : Sample K C}

def coeff (z : 𝓞 K) := μ.real (S z) / μ.real (⋃ t ∈ T₀, S t)

theorem good_rectangle (hM : 0 < N)
    (G : Good Z (fun z => points B₀ (N • z) N) W cap X ε a) (hT : T₀ ⊆ Z)
    (i : C) (q : Ideal (𝓞 K)) (hq : q ≠ ⊥) (hn : (Ideal.absNorm q : ℝ) ≤ X)
    (v : 𝓞 K ⧸ q) (hv : IsUnit v) (hε : 0 ≤ ε)
    (hs : ∀ z ∈ T₀, MeasurableSet (S z))
    (hd : (↑T₀ : Set (𝓞 K)).PairwiseDisjoint S)
    (hm : 0 < μ.real (⋃ z ∈ T₀, S z))
    (A : Set Y) (hA : MeasurableSet A) (R : 𝓞 K → Prop) [DecidablePred R]
    (B : Finset (𝓞 K))
    (hg : ∀ z ∈ T₀, z ∉ B → ∀ x ∈ tile B₀ N z, ∀ y ∈ S z, R x ↔ y ∈ A) :
    |(∑ x ∈ T₀.biUnion (tile B₀ N) with Ideal.Quotient.mk q x = v ∧ R x,
      mix B₀ N (coeff T₀ μ S) (a.2 i) x) -
      1 / (Nat.card (𝓞 K ⧸ q)ˣ : ℝ) * μ.real A| ≤
      ε + (∑ z ∈ T₀ with z ∈ B, μ.real (S z)) + (1 - μ.real (⋃ z ∈ T₀, S z)) := by
  letI : Finite (𝓞 K ⧸ q) := (Ideal.absNorm_ne_zero_iff q).mp (mt Ideal.absNorm_eq_zero_iff.mp hq)
  have hp : ∀ z ∈ T₀, 0 ≤ coeff T₀ μ S z := fun _ _ =>
    div_nonneg measureReal_nonneg hm.le
  have hpt : ∑ z ∈ T₀, coeff T₀ μ S z = 1 := by
    unfold coeff
    rw [← sum_div, ← measureReal_biUnion_finset hd hs, div_self hm.ne']
  have hphi : (1:ℝ) ≤ Nat.card (𝓞 K ⧸ q)ˣ := by
    exact_mod_cast Nat.card_pos (α := (𝓞 K ⧸ q)ˣ)
  refine rectangle B₀ N T₀ (coeff T₀ μ S) (a.2 i) μ hM hp hpt
      (fun z _ x _ => (G.atom i z x).1) ?_ (fun x => Ideal.Quotient.mk q x = v) R
      ⟨by positivity, one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 1) hphi |>.trans (by norm_num)⟩
      hε ?_ S hs hd A hA B ?_ hg
  · intro z hz
    simpa only [tile, nsmul_eq_mul] using G.total i z (hT hz)
  · intro z hz
    simpa only [tile, nsmul_eq_mul] using G.residue i z (hT hz) q hq hn v hv
  · intro z _
    exact mul_div_cancel₀ _ hm.ne' |>.trans (by rfl)

/-- The normalized continuous cell masses give a probability on the
integral points in the retained tiles. -/
theorem good_mass (hM : 0 < N)
    (G : Good Z (fun z => points B₀ (N • z) N) W cap X ε a) (hT : T₀ ⊆ Z)
    (i : C) (hs : ∀ z ∈ T₀, MeasurableSet (S z))
    (hd : (↑T₀ : Set (𝓞 K)).PairwiseDisjoint S)
    (hm : 0 < μ.real (⋃ z ∈ T₀, S z)) :
    ∑ x ∈ T₀.biUnion (tile B₀ N), mix B₀ N (coeff T₀ μ S) (a.2 i) x = 1 := by
  apply mix_mass B₀ N T₀ (coeff T₀ μ S) (a.2 i) hM
  · unfold coeff
    rw [← sum_div, ← measureReal_biUnion_finset hd hs, div_self hm.ne']
  · intro z hz
    simpa only [tile, nsmul_eq_mul] using G.total i z (hT hz)

omit [IsProbabilityMeasure μ] in
/-- The mass cap on one cell is multiplied by the local mass cap. -/
theorem good_atoms (hM : 0 < N)
    (G : Good Z (fun z => points B₀ (N • z) N) W cap X ε a) (i : C)
    (hm : 0 < μ.real (⋃ z ∈ T₀, S z)) {U : ℝ} (hU : ∀ z ∈ T₀, μ.real (S z) ≤ U)
    (x : 𝓞 K) (hx : x ∈ T₀.biUnion (tile B₀ N)) :
    mix B₀ N (coeff T₀ μ S) (a.2 i) x ∈
      Set.Icc 0 ((U / μ.real (⋃ z ∈ T₀, S z)) * cap) := by
  exact mix_atoms B₀ N T₀ (coeff T₀ μ S) (a.2 i) hM
    (fun z hz => ⟨div_nonneg measureReal_nonneg hm.le,
      div_le_div_of_nonneg_right (hU z hz) hm.le⟩) (fun z _ x _ => G.atom i z x) x hx

/-- Retaining and mixing different collections of tiles at different
labels does not affect the original coprimality property. -/
theorem good_coprime (G : Good Z (fun z => points B₀ (N • z) N) W cap X ε a)
    (i j : C) (hij : i ≠ j) (p₁ p₂ : 𝓞 K → ℝ) {x y : 𝓞 K}
    (hx : mix B₀ N p₁ (a.2 i) x ≠ 0) (hy : mix B₀ N p₂ (a.2 j) y ≠ 0) :
    IsCoprime x y :=
  G.pairwise i j hij (index B₀ N x) (index B₀ N y) x y
    (right_ne_zero_of_mul hx) (right_ne_zero_of_mul hy)

end Specialization
end TilePartition
#print axioms TilePartition.unique
#print axioms TilePartition.disjoint
#print axioms TilePartition.scaled_distance
#print axioms TilePartition.scaled_diameter
#print axioms TilePartition.mix_mass
#print axioms TilePartition.mix_atoms
#print axioms TilePartition.mix_test
#print axioms TilePartition.mix_lipschitz
#print axioms TilePartition.rectangle
#print axioms TilePartition.good_rectangle
#print axioms TilePartition.good_mass
#print axioms TilePartition.good_atoms
#print axioms TilePartition.good_coprime
