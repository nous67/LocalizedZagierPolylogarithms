import Mathlib

/-!
# One-step pruning for finite torus polynomials

The test factors can be complex and the frequency map need not be injective.
A pre-cut probability bound on a full frequency fibre controls the
perturbation caused by conditioning. The cut is selected once from all
original packets. No hypothesis about the modified Fourier sums or their
coefficients is needed. Arithmetic separation, prime incidence and the
original scaled fibre bound remain inputs.
-/

open MeasureTheory UnitAddTorus
open scoped ComplexConjugate

noncomputable section
namespace WeightFive.UniformPruning
local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

variable {d T : Type*} [Fintype d] [Fintype T]

def haar (d : Type*) [Fintype d] : Measure (UnitAddTorus d) := volume

instance : IsProbabilityMeasure (haar d) :=
  inferInstanceAs (IsProbabilityMeasure (volume : Measure (UnitAddTorus d)))

def series (z : T → d → ℤ) (a : T → ℂ) (t : UnitAddTorus d) : ℂ :=
  ∑ x, a x * mFourier (z x) t

theorem series_int (z : T → d → ℤ) (a : T → ℂ) :
    Integrable (fun t => ‖series z a t‖ ^ 2) (haar d) := by
  have hc : Continuous (series z a) :=
    continuous_finset_sum _ fun x _ => continuous_const.mul (mFourier (z x)).continuous
  exact (hc.norm.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)


/-- The same frequency can occur at many tuples. A mass bound on its
whole fibre is enough for the old coefficients and their perturbations. -/
theorem fibre_energy (z : T → d → ℤ) (a : T → ℂ) {s M : ℝ}
    (hs : 0 ≤ s) (hM : ∀ x, s * ∑ y with z y = z x, ‖a y‖ ≤ M) :
    s * (∫ t, ‖series z a t‖ ^ 2 ∂haar d) ≤ (∑ x, ‖a x‖) * M := by
  have ortho (x y : T) :
      ∫ t, mFourier (z x) t * conj (mFourier (z y) t) ∂haar d =
        if z y = z x then 1 else 0 := by
    have h := (orthonormal_iff_ite.mp (orthonormal_mFourier (d := d))) (z y) (z x)
    simpa only [ContinuousMap.inner_toLp, haar] using h
  let f := fun (x y : T) (t : UnitAddTorus d) =>
    (a x * conj (a y)) * (mFourier (z x) t * conj (mFourier (z y) t))
  have hf (x y : T) : Integrable (f x y) (haar d) := by
    have hc : Continuous (f x y) := continuous_const.mul
      ((mFourier (z x)).continuous.mul (continuous_star.comp (mFourier (z y)).continuous))
    exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have expansion (t : UnitAddTorus d) :
      ((‖series z a t‖ ^ 2 : ℝ) : ℂ) = ∑ x, ∑ y, f x y t := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, series, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [map_mul]
    unfold f
    ring
  have eq : ((∫ t, ‖series z a t‖ ^ 2 ∂haar d : ℝ) : ℂ) =
      ∑ x, ∑ y with z y = z x, a x * conj (a y) := by
    rw [← integral_complex_ofReal]
    simp_rw [expansion]
    rw [integral_finset_sum _ (fun x _ => integrable_finset_sum _ fun y _ => hf x y)]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [integral_finset_sum _ (fun y _ => hf x y), Finset.sum_filter]
    refine Finset.sum_congr rfl fun y _ => ?_
    unfold f
    rw [integral_const_mul, ortho]
    split <;> simp
  have hn : 0 ≤ ∫ t, ‖series z a t‖ ^ 2 ∂haar d := integral_nonneg fun _ => sq_nonneg _
  have iden := congrArg norm eq
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hn] at iden
  rw [iden, Finset.sum_mul]
  refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) hs).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun x _ => ?_
  refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) hs).trans ?_
  simp_rw [norm_mul, RCLike.norm_conj]
  rw [← Finset.mul_sum, mul_left_comm]
  exact mul_le_mul_of_nonneg_left (hM x) (norm_nonneg _)

variable [DecidableEq T]

def conditioned (p : T → ℝ) (A : Finset T) (x : T) : ℝ :=
  if x ∈ A then p x / (∑ y ∈ A, p y) else 0

/-- Conditioning costs exactly twice the discarded mass in ℓ¹.
When at least half survives, the absolute change is at most the old
mass, even pointwise. -/
theorem condition_change (p : T → ℝ) (A : Finset T) (hp : ∀ x, 0 ≤ p x)
    (hn : ∑ x, p x = 1) (ha : 1/2 ≤ ∑ x ∈ A, p x) :
    (∀ x, |conditioned p A x - p x| ≤ p x) ∧
    ∑ x, |conditioned p A x - p x| = 2 * (1 - ∑ x ∈ A, p x) := by
  let m := ∑ x ∈ A, p x
  have hm : 0 < m := lt_of_lt_of_le (by norm_num) ha
  have hm' : m ≤ 1 :=
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ A) fun x _ _ => hp x).trans_eq hn
  have keep (x : T) (hx : x ∈ A) :
      |conditioned p A x - p x| = p x / m - p x := by
    have h : p x ≤ p x / m := (le_div_iff₀ hm).mpr (mul_le_of_le_one_right (hp x) hm')
    simp only [conditioned, if_pos hx]
    exact abs_of_nonneg (sub_nonneg.mpr h)
  have drop (x : T) (hx : x ∉ A) : |conditioned p A x - p x| = p x := by
    simp [conditioned, hx, abs_of_nonneg (hp x)]
  constructor
  · intro x
    by_cases hx : x ∈ A
    · rw [keep x hx, sub_le_iff_le_add, div_le_iff₀ hm]
      have hh : 1/2 ≤ m := ha
      nlinarith [mul_le_mul_of_nonneg_left hh (hp x)]
    · exact (drop x hx).le
  · rw [← Finset.sum_add_sum_compl A]
    have hsum := Finset.sum_add_sum_compl A p
    rw [hn] at hsum
    rw [Finset.sum_congr rfl keep,
        Finset.sum_congr (s₁ := Aᶜ) rfl (fun x hx => drop x (Finset.mem_compl.mp hx)),
        Finset.sum_sub_distrib, ← Finset.sum_div, div_self hm.ne']
    linarith

omit [DecidableEq T] [Fintype T] in
/-- The covering sets can overlap. -/
theorem cover_sum {U : Type*} (s : Finset T) (f : T → ℝ) (hf : ∀ x, 0 ≤ f x)
    (w : Finset U) (D : U → Finset T)
    (h : ∀ x ∈ s, ∃ u ∈ w, x ∈ D u) {b : ℝ} (hb : ∀ u ∈ w, ∑ x ∈ D u, f x ≤ b) :
    ∑ x ∈ s, f x ≤ w.card * b := by
  classical
  calc
    _ ≤ ∑ x ∈ s, ∑ u ∈ w, if x ∈ D u then f x else 0 := by
      refine Finset.sum_le_sum fun x hx => ?_
      obtain ⟨u, hu, hx'⟩ := h x hx
      have h₁ : ∀ v ∈ w, 0 ≤ if x ∈ D v then f x else 0 :=
        fun v _ => by split <;> simp [hf x]
      simpa only [if_pos hx'] using Finset.single_le_sum h₁ hu
    _ ≤ ∑ _u ∈ w, b := by
      rw [Finset.sum_comm]
      refine Finset.sum_le_sum fun u hu => ?_
      rw [← Finset.sum_filter]
      exact (Finset.sum_le_sum_of_subset_of_nonneg
        (fun x hx => (Finset.mem_filter.mp hx).2) (fun x _ _ => hf x)).trans (hb u hu)
    _ = _ := by simp [nsmul_eq_mul]

omit [DecidableEq T] in
theorem weighted_energy (z : T → d → ℤ) (p : T → ℝ) (a : T → ℂ) {s M K : ℝ}
    (hs : 0 ≤ s) (hK : 0 ≤ K) (ha : ∀ x, ‖a x‖ ≤ K * p x)
    (hM : ∀ x, s * ∑ y with z y = z x, p y ≤ M) :
    s * (∫ t, ‖series z a t‖ ^ 2 ∂haar d) ≤ (∑ x, ‖a x‖) * (K * M) := by
  apply fibre_energy z a hs
  intro x
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun y _ => ha y) hs).trans ?_
  rw [← Finset.mul_sum, mul_left_comm]
  exact mul_le_mul_of_nonneg_left (hM x) hK

def coeff (p : T → ℝ) (c : T → ℂ) (x : T) : ℂ := p x * c x

omit [DecidableEq T] [Fintype T] in
theorem coeff_le (p : T → ℝ) (c : T → ℂ) {K : ℝ} (hc : ∀ x, ‖c x‖ ≤ K) (x : T) :
    ‖coeff p c x‖ ≤ K * |p x| := by
  rw [coeff, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_comm]
  exact mul_le_mul_of_nonneg_right (hc x) (abs_nonneg _)

omit [DecidableEq T] in
theorem original (z : T → d → ℤ) (p : T → ℝ) (c : T → ℂ)
    (hp : ∀ x, 0 ≤ p x) (hn : ∑ x, p x = 1)
    {s M K : ℝ} (hs : 0 ≤ s) (hK : 0 ≤ K) (hm : 0 ≤ M) (hc : ∀ x, ‖c x‖ ≤ K)
    (hM : ∀ x, s * ∑ y with z y = z x, p y ≤ M) :
    s * (∫ t, ‖series z (coeff p c) t‖ ^ 2 ∂haar d) ≤ K^2 * M := by
  have h (x : T) : ‖coeff p c x‖ ≤ K * p x := by
    simpa only [abs_of_nonneg (hp x)] using coeff_le p c hc x
  refine (weighted_energy z p _ hs hK h hM).trans ?_
  refine (mul_le_mul_of_nonneg_right (Finset.sum_le_sum fun x _ => h x)
    (mul_nonneg hK hm)).trans ?_
  rw [← Finset.mul_sum, hn]
  exact le_of_eq (by ring)

theorem change_energy (z : T → d → ℤ) (p : T → ℝ) (c : T → ℂ) (A : Finset T)
    (hp : ∀ x, 0 ≤ p x) (hn : ∑ x, p x = 1) (ha : 1/2 ≤ ∑ x ∈ A, p x)
    {s M K : ℝ} (hs : 0 ≤ s) (hK : 0 ≤ K) (hm : 0 ≤ M) (hc : ∀ x, ‖c x‖ ≤ K)
    (hM : ∀ x, s * ∑ y with z y = z x, p y ≤ M) :
    s * (∫ t, ‖series z (coeff (conditioned p A) c) t - series z (coeff p c) t‖ ^ 2 ∂haar d)
      ≤ 2 * (1 - ∑ x ∈ A, p x) * (K^2 * M) := by
  obtain ⟨hpt, htv⟩ := condition_change p A hp hn ha
  let r := fun x => conditioned p A x - p x
  have diff (t : UnitAddTorus d) :
      series z (coeff (conditioned p A) c) t - series z (coeff p c) t =
        series z (coeff r c) t := by
    simp only [series, coeff, r, Complex.ofReal_sub, sub_mul, Finset.sum_sub_distrib]
  simp_rw [diff]
  have h (x : T) : ‖coeff r c x‖ ≤ K * p x :=
    (coeff_le r c hc x).trans (mul_le_mul_of_nonneg_left (hpt x) hK)
  refine (weighted_energy z p _ hs hK h hM).trans ?_
  refine (mul_le_mul_of_nonneg_right (Finset.sum_le_sum fun x _ => coeff_le r c hc x)
    (mul_nonneg hK hm)).trans ?_
  rw [← Finset.mul_sum]
  unfold r
  rw [htv]
  exact le_of_eq (by ring)

omit [DecidableEq T] in
theorem localized (z : T → d → ℤ) (a b : T → ℂ) (s : ℝ) (hs : 0 ≤ s)
    (R : Set (UnitAddTorus d)) :
    s * (∫ t in R, ‖series z b t‖ ^ 2 ∂haar d) ≤
      2 * (s * (∫ t in R, ‖series z a t‖ ^ 2 ∂haar d)) +
      2 * (s * (∫ t, ‖series z b t - series z a t‖ ^ 2 ∂haar d)) := by
  have he : Integrable (fun t => ‖series z b t - series z a t‖ ^ 2) (haar d) := by
    simpa only [series, sub_mul, Finset.sum_sub_distrib] using
      series_int z (fun x => b x - a x)
  have hef := he.integrableOn (s := R)
  have haf := (series_int z a).integrableOn (s := R)
  have h₁ : (∫ t in R, ‖series z b t‖ ^ 2 ∂haar d) ≤
      ∫ t in R, 2 * ‖series z a t‖ ^ 2 + 2 * ‖series z b t - series z a t‖ ^ 2 ∂haar d := by
    refine integral_mono (series_int z b).integrableOn
      ((haf.const_mul 2).add (hef.const_mul 2)) fun t => ?_
    have h : ‖series z b t‖ ≤ ‖series z b t - series z a t‖ + ‖series z a t‖ := by
      simpa only [sub_add_cancel] using norm_add_le (series z b t - series z a t) (series z a t)
    refine (pow_le_pow_left₀ (norm_nonneg _) h 2).trans ?_
    nlinarith [sq_nonneg (‖series z b t - series z a t‖ - ‖series z a t‖)]
  rw [integral_add (haf.const_mul 2) (hef.const_mul 2), integral_const_mul, integral_const_mul] at h₁
  have h₂ := setIntegral_le_integral (s := R) he (Filter.Eventually.of_forall fun _ => sq_nonneg _)
  linarith only [mul_le_mul_of_nonneg_left h₁ hs, mul_le_mul_of_nonneg_left h₂ hs]

variable {I Q U L : Type*} [Fintype I] [Fintype Q] [Fintype U] [Fintype L]
  [DecidableEq Q] [DecidableEq U]

def heavy (D : U → Finset Q) (E : I → Q → ℝ) (δ : ℝ) : Finset U :=
  Finset.univ.filter fun u => δ < ∑ i, ∑ q ∈ D u, E i q

omit [DecidableEq T] in
theorem loss (D : U → Finset Q) (E : I → Q → ℝ)
    (p : T → ℝ) (v : T → U) (hp : ∀ x, 0 ≤ p x)
    {δ ρ B : ℝ} (hδ : 0 < δ) (hρ : 0 ≤ ρ)
    (hd : ∀ q, ∑ x with q ∈ D (v x), p x ≤ ρ)
    (he : ∀ i q, 0 ≤ E i q) (hB : ∀ i, ∑ q, E i q ≤ B) :
    ∑ x with v x ∈ heavy D E δ, p x ≤ (Fintype.card I : ℝ) * ρ * B / δ := by
  apply (le_div_iff₀ hδ).mpr
  let score := fun x => ∑ i, ∑ q ∈ D (v x), E i q
  calc
    _ = ∑ x with v x ∈ heavy D E δ, p x * δ := Finset.sum_mul _ _ _
    _ ≤ ∑ x with v x ∈ heavy D E δ, p x * score x := by
      refine Finset.sum_le_sum fun x hx => mul_le_mul_of_nonneg_left ?_ (hp x)
      have h := (Finset.mem_filter.mp hx).2
      exact (Finset.mem_filter.mp h).2.le
    _ ≤ ∑ x, p x * score x := by
      refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun x _ _ =>
        mul_nonneg (hp x) (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun q _ => he i q)
    _ = ∑ i, ∑ q, (∑ x with q ∈ D (v x), p x) * E i q := by
      have eq (x : T) (i : I) : (∑ q ∈ D (v x), E i q) =
          ∑ q, if q ∈ D (v x) then E i q else 0 := by
        rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
      simp only [score, eq, Finset.mul_sum, Finset.sum_mul, Finset.sum_filter,
        mul_ite, ite_mul, mul_zero, zero_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ ≤ ∑ _i : I, ρ * B := by
      refine Finset.sum_le_sum fun i _ => ?_
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (hB i) hρ)
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun q _ => mul_le_mul_of_nonneg_right (hd q) (he i q)
    _ = _ := by simp [nsmul_eq_mul, mul_assoc]

def survivors (v : L → T → U) (C : Finset U) : Finset T :=
  Finset.univ.filter fun x => ∀ l, v l x ∉ C

omit [Fintype U] in
theorem survivor_loss (p : T → ℝ) (v : L → T → U) (C : Finset U)
    (hp : ∀ x, 0 ≤ p x) (hn : ∑ x, p x = 1)
    {m : ℝ} (h : ∀ l, ∑ x with v l x ∈ C, p x ≤ m) :
    1 - (∑ x ∈ survivors v C, p x) ≤ Fintype.card L * m := by
  have hsum := Finset.sum_add_sum_compl (survivors v C) p
  rw [hn] at hsum
  rw [show 1 - (∑ x ∈ survivors v C, p x) = ∑ x ∈ (survivors v C)ᶜ, p x by linarith]
  rw [← Finset.card_univ]
  refine cover_sum _ p hp Finset.univ (fun l => Finset.univ.filter fun x => v l x ∈ C)
    ?_ (fun l _ => h l)
  intro x hx
  simpa [survivors] using hx

def packet (z : T → d → ℤ) (a : T → ℂ) (s : ℝ) (R : Set (UnitAddTorus d)) : ℝ :=
  s * (∫ t in R, ‖series z a t‖ ^ 2 ∂haar d)

omit [DecidableEq Q] [DecidableEq T] [Fintype Q] in
theorem packet_union (z : T → d → ℤ) (a : T → ℂ) (s : ℝ)
    (R : Q → Set (UnitAddTorus d)) (hr : ∀ q, MeasurableSet (R q))
    (hd : Pairwise fun q r => Disjoint (R q) (R r)) (S : Finset Q) :
    packet z a s (⋃ q ∈ S, R q) = ∑ q ∈ S, packet z a s (R q) := by
  unfold packet
  rw [integral_biUnion_finset S (fun q _ => hr q)
    (fun _ _ _ _ h => hd h) (fun _ _ => (series_int z a).integrableOn), Finset.mul_sum]

omit [DecidableEq Q] [Fintype Q] [DecidableEq U] in
theorem retained (D : U → Finset Q) (E : I → Q → ℝ) (he : ∀ i q, 0 ≤ E i q)
    (δ : ℝ) (i : I) (W : Finset U) (hw : ∀ u ∈ W, u ∉ heavy D E δ)
    (S : Finset Q) (hs : ∀ q ∈ S, ∃ u ∈ W, q ∈ D u) :
    ∑ q ∈ S, E i q ≤ W.card * δ := by
  refine cover_sum S (E i) (he i) W D hs fun u hu => ?_
  have h : ∑ j, ∑ q ∈ D u, E j q ≤ δ :=
    le_of_not_gt fun h => hw u hu (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
  exact (Finset.single_le_sum (f := fun j => ∑ q ∈ D u, E j q)
    (fun j _ => Finset.sum_nonneg fun q _ => he j q) (Finset.mem_univ i)).trans h

/-- One cut, determined entirely by the original series. Here i indexes tests,
x indexes free tuples, v i l x is one entry of x, z i x is the full grouped
frequency and D u lists the conductors sharing a prime with u. The same
cut works for every label law w satisfying the incidence bound, even if w
is chosen later. The second conclusion uses the actual renormalized law
and an arbitrary frozen set W. Taking W to be a singleton gives the bound
for the common prime witnessing one gcd triple. -/
theorem uniform_pruning (D : U → Finset Q) (v : I → L → T → U)
    (p : I → T → ℝ) (c : I → T → ℂ) (z : I → T → d → ℤ)
    (s : I → ℝ) (R : I → Q → Set (UnitAddTorus d))
    {δ ρ M K m : ℝ} (hδ : 0 < δ) (hρ : 0 ≤ ρ) (hm : 0 ≤ M) (hK : 0 ≤ K)
    (hp : ∀ i x, 0 ≤ p i x) (hn : ∀ i, ∑ x, p i x = 1)
    (hc : ∀ i x, ‖c i x‖ ≤ K) (hs : ∀ i, 0 ≤ s i)
    (hM : ∀ i x, s i * ∑ y with z i y = z i x, p i y ≤ M)
    (hd : ∀ i l q, ∑ x with q ∈ D (v i l x), p i x ≤ ρ)
    (hr : ∀ i q, MeasurableSet (R i q))
    (hdis : ∀ i, Pairwise fun q r => Disjoint (R i q) (R i r))
    (hbudget : (Fintype.card I : ℝ) * ρ * (K^2 * M) / δ ≤ m)
    (hsmall : (Fintype.card L : ℝ) * m ≤ 1/2) :
    ∃ C : Finset U,
      (∀ w : U → ℝ, (∀ u, 0 ≤ w u) → (∀ q, ∑ u with q ∈ D u, w u ≤ ρ) →
        ∑ u ∈ C, w u ≤ m) ∧
      ∀ i : I, 1 - (∑ x ∈ survivors (v i) C, p i x) ≤ Fintype.card L * m ∧
        ∀ W : Finset U, (∀ u ∈ W, u ∉ C) →
        ∀ S : Finset Q, (∀ q ∈ S, ∃ u ∈ W, q ∈ D u) →
          packet (z i) (coeff (conditioned (p i) (survivors (v i) C)) (c i)) (s i)
            (⋃ q ∈ S, R i q) ≤
          2 * (W.card * δ) + 4 * (Fintype.card L * m) * (K^2 * M) := by
  let a := fun i => coeff (p i) (c i)
  let E := fun i q => packet (z i) (a i) (s i) (R i q)
  let C := heavy D E δ
  have he : ∀ i q, 0 ≤ E i q :=
    fun i _ => mul_nonneg (hs i) (integral_nonneg fun _ => sq_nonneg _)
  have hb (i : I) : ∑ q, E i q ≤ K^2 * M := by
    change ∑ q, packet (z i) (a i) (s i) (R i q) ≤ _
    rw [← packet_union _ _ _ _ (hr i) (hdis i)]
    refine le_trans ?_ (original (z i) (p i) (c i) (hp i) (hn i)
      (hs i) hK hm (hc i) (hM i))
    exact mul_le_mul_of_nonneg_left (setIntegral_le_integral (series_int (z i) (a i))
      (Filter.Eventually.of_forall fun _ => sq_nonneg _)) (hs i)
  refine ⟨C, ?_, ?_⟩
  · intro w hw hdw
    have bound := (loss D E w id hw hδ hρ hdw he hb).trans hbudget
    simpa only [id, Finset.filter_mem_eq_inter, Finset.univ_inter] using bound
  intro i
  let A := survivors (v i) C
  have ha : 1 - (∑ x ∈ A, p i x) ≤ Fintype.card L * m :=
    survivor_loss (p i) (v i) C (hp i) (hn i)
      fun l => (loss D E (p i) (v i l) (hp i) hδ hρ (hd i l) he hb).trans hbudget
  refine ⟨ha, ?_⟩
  intro W hw S hS
  have hA : 1/2 ≤ ∑ x ∈ A, p i x := by linarith only [ha,hsmall]
  have hlocal : packet (z i) (a i) (s i) (⋃ q ∈ S, R i q) ≤ W.card * δ := by
    rw [packet_union _ _ _ _ (hr i) (hdis i)]
    exact retained D E he δ i W hw S hS
  have hchange := change_energy (z i) (p i) (c i) A (hp i) (hn i) hA (hs i) hK hm (hc i) (hM i)
  have hbound := mul_le_mul_of_nonneg_right ha (show 0 ≤ K^2 * M by positivity)
  refine (localized (z i) (a i) (coeff (conditioned (p i) A) (c i)) (s i) (hs i)
    (⋃ q ∈ S, R i q)).trans ?_
  unfold packet a at hlocal
  unfold a
  linarith only [hlocal,hchange,hbound]

variable [DecidableEq L]

/-- For product laws, the conditioned law in uniform_pruning agrees
pointwise with pruning and normalizing each label separately. -/
theorem condition_product (w : L → U → ℝ) (C : Finset U) (x : L → U) :
    conditioned (fun y => ∏ l, w l (y l))
      (survivors (fun l (y : L → U) => y l) C) x =
    ∏ l, conditioned (w l) Cᶜ (x l) := by
  have hz : (∑ y ∈ survivors (fun l (y : L → U) => y l) C, ∏ l, w l (y l)) =
      ∏ l, ∑ u ∈ Cᶜ, w l u := by
    have h (l : L) : (∑ u ∈ Cᶜ, w l u) = ∑ u, if u ∉ C then w l u else 0 := by
      rw [← Finset.sum_filter]
      congr 1
      ext u
      simp
    simp_rw [h]
    rw [Fintype.prod_sum, survivors, Finset.sum_filter]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.prod_ite_zero]
    simp
  unfold conditioned
  rw [hz, Finset.prod_ite_zero, Finset.prod_div_distrib]
  simp [survivors]

omit [DecidableEq U] [Fintype Q] in
/-- The tuple incidence hypothesis reduces to the original single-label
bound when the input weights form a product law. -/
theorem product_incidence (w : L → U → ℝ) (hw : ∀ l, ∑ u, w l u = 1)
    (D : U → Finset Q) (l₀ : L) (q : Q) :
    (∑ x : L → U with q ∈ D (x l₀), ∏ l, w l (x l)) =
      ∑ u with q ∈ D u, w l₀ u := by
  let f := fun (l : L) (u : U) =>
    w l u * (if l = l₀ then (if q ∈ D u then (1 : ℝ) else 0) else 1)
  have prod (x : L → U) : ∏ l, f l (x l) = if q ∈ D (x l₀) then ∏ l, w l (x l) else 0 := by
    unfold f
    rw [Finset.prod_mul_distrib, Fintype.prod_ite_eq']
    simp
  have mass : (∏ l, ∑ u, f l u) = ∑ u with q ∈ D u, w l₀ u := by
    rw [Finset.prod_eq_single l₀]
    · simp [Finset.sum_filter, f]
    · intro l _ h
      simp [f, h, hw l]
    · simp
  rw [← mass, Fintype.prod_sum, Finset.sum_filter]
  exact Finset.sum_congr rfl fun x _ => (prod x).symm

end WeightFive.UniformPruning
end
