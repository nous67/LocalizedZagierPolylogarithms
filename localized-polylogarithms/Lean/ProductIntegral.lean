import GridIntegral

/-!
# Quadrature for several free labels

Replacing one marginal amounts to sampling a fresh coordinate in the
product measure. Fubini reduces this change to a one-label estimate.
The estimates telescope with a loss linear in the number of labels.
-/

noncomputable section
open Finset MeasureTheory NumberField
open scoped Classical ENNReal

namespace ProductIntegral

variable {I X : Type*} [Fintype I] [MeasurableSpace X]

private theorem refresh (μ ν : I → Measure X)
    [∀ i, IsProbabilityMeasure (μ i)] [∀ i, IsProbabilityMeasure (ν i)]
    (i : I) (h : ∀ j, j ≠ i → μ j = ν j) :
    MeasurePreserving (fun z : (I → X) × X => Function.update z.1 i z.2)
      ((Measure.pi μ).prod (ν i)) (Measure.pi ν) := by
  refine ⟨measurable_update', (Measure.pi_eq fun s hs => ?_).symm⟩
  let r j := if j = i then Set.univ else s j
  have he : (fun z : (I → X) × X => Function.update z.1 i z.2) ⁻¹' (Set.univ.pi s) =
      (Set.univ.pi r) ×ˢ s i := by
    ext z
    simp only [Set.mem_preimage, Set.mem_prod, Set.mem_univ_pi]
    constructor
    · intro hz
      refine ⟨fun j => ?_, by simpa using hz i⟩
      by_cases hj : j = i
      · simp [r,hj]
      · simpa [r,hj] using hz j
    · rintro ⟨hz,hi⟩ j
      by_cases hj : j = i
      · subst j; simpa using hi
      · simpa [r,hj] using hz j
  rw [Measure.map_apply measurable_update' (MeasurableSet.univ_pi hs), he,
    Measure.prod_prod, Measure.pi_pi]
  rw [← prod_erase_mul _ (fun j => μ j (r j)) (mem_univ i),
    ← prod_erase_mul _ (fun j => ν j (s j)) (mem_univ i),
    show r i = Set.univ by simp [r], measure_univ, mul_one]
  congr 1
  exact prod_congr rfl fun j hj => by simp [r, ne_of_mem_erase hj, h j (ne_of_mem_erase hj)]

private theorem resample (μ ν : I → Measure X)
    [∀ i, IsProbabilityMeasure (μ i)] [∀ i, IsProbabilityMeasure (ν i)]
    (i : I) (h : ∀ j, j ≠ i → μ j = ν j) (f : (I → X) → ℂ)
    (hf : Integrable f (Measure.pi ν)) :
    Integrable (fun y : I → X => ∫ u, f (Function.update y i u) ∂ν i) (Measure.pi μ) ∧
    (∫ y, f y ∂Measure.pi ν) =
      ∫ y : I → X, ∫ u, f (Function.update y i u) ∂ν i ∂Measure.pi μ := by
  have hp := refresh μ ν i h
  have hi := hp.integrable_comp_of_integrable hf
  refine ⟨hi.integral_prod_left, ?_⟩
  refine Eq.trans ?_ (integral_prod _ hi)
  have ha := hf.aestronglyMeasurable
  rw [← hp.map_eq] at ha
  exact (congrArg (fun ρ => ∫ y, f y ∂ρ) hp.map_eq.symm).trans
    (integral_map hp.measurable.aemeasurable ha)

private theorem ae_pi (μ : I → Measure X) [∀ i, IsProbabilityMeasure (μ i)]
    (K : I → Set X) (h : ∀ i, ∀ᵐ x ∂μ i, x ∈ K i) :
    ∀ᵐ y ∂Measure.pi μ, ∀ i, y i ∈ K i := by
  rw [ae_all_iff]
  intro i
  exact (Measure.quasiMeasurePreserving_eval μ i).ae (h i)

section Lipschitz
variable [MetricSpace X] [BorelSpace X] [SecondCountableTopology X]

private theorem integral_on (μ : I → Measure X) [∀ i, IsProbabilityMeasure (μ i)]
    (K : I → Set X) (hc : ∀ i, IsCompact (K i)) (hs : ∀ i, ∀ᵐ x ∂μ i, x ∈ K i)
    (f : (I → X) → ℂ) (hf : ContinuousOn f (Set.univ.pi K)) :
    Integrable f (Measure.pi μ) := by
  have c := isCompact_univ_pi hc
  have hi : IntegrableOn f (Set.univ.pi K) (Measure.pi μ) := hf.integrableOn_compact c
  refine (hi.integrable_indicator c.measurableSet).congr ?_
  filter_upwards [ae_pi μ K hs] with y hy
  exact Set.indicator_of_mem (Set.mem_univ_pi.mpr hy) _

private theorem replace_one (μ ν : I → Measure X)
    [∀ i, IsProbabilityMeasure (μ i)] [∀ i, IsProbabilityMeasure (ν i)]
    (i : I) (h : ∀ j, j ≠ i → μ j = ν j)
    (K : I → Set X) (hc : ∀ j, IsCompact (K j))
    (hm : ∀ j, ∀ᵐ x ∂μ j, x ∈ K j) (hn : ∀ j, ∀ᵐ x ∂ν j, x ∈ K j)
    {L δ : ℝ} (hL : 0 ≤ L)
    (he : ∀ g : X → ℂ, (∀ x ∈ K i, ‖g x‖ ≤ 1) →
      (∀ x ∈ K i, ∀ y ∈ K i, ‖g x - g y‖ ≤ L * dist x y) →
      ‖(∫ x, g x ∂ν i) - ∫ x, g x ∂μ i‖ ≤ δ)
    (f : (I → X) → ℂ) (hb : ∀ x, (∀ j, x j ∈ K j) → ‖f x‖ ≤ 1)
    (hl : ∀ x, (∀ j, x j ∈ K j) → ∀ y, (∀ j, y j ∈ K j) →
      ‖f x - f y‖ ≤ L * dist x y) :
    ‖(∫ x, f x ∂Measure.pi ν) - ∫ x, f x ∂Measure.pi μ‖ ≤ δ := by
  have hf : LipschitzOnWith ⟨L,hL⟩ f (Set.univ.pi K) := by
    refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
    rw [dist_eq_norm]
    exact hl x (Set.mem_univ_pi.mp hx) y (Set.mem_univ_pi.mp hy)
  obtain ⟨ia,ea⟩ := resample μ ν i h f (integral_on ν K hc hn f hf.continuousOn)
  obtain ⟨ib,eb⟩ := resample μ μ i (fun _ _ => rfl) f
    (integral_on μ K hc hm f hf.continuousOn)
  rw [ea,eb, ← integral_sub ia ib]
  refine (norm_integral_le_of_norm_le_const (C := δ) ?_).trans_eq (by simp)
  filter_upwards [ae_pi μ K hm] with y hy
  have ok (a : X) (ha : a ∈ K i) : ∀ j, Function.update y i a j ∈ K j := by
    intro j
    by_cases hj : j = i
    · subst j; simpa using ha
    · simpa [hj] using hy j
  refine he (fun u => f (Function.update y i u)) (fun a ha => hb _ (ok a ha)) ?_
  intro a ha b hb'
  refine (hl _ (ok a ha) _ (ok b hb')).trans (mul_le_mul_of_nonneg_left ?_ hL)
  refine (dist_pi_le_iff dist_nonneg).mpr fun j => ?_
  by_cases hj : j = i
  · subst j; simp
  · simp [hj, dist_nonneg]

/-- Replace an arbitrary finite family of marginals on compact supports. -/
theorem telescope (μ ν : I → Measure X)
    [∀ i, IsProbabilityMeasure (μ i)] [∀ i, IsProbabilityMeasure (ν i)]
    (K : I → Set X) (hc : ∀ j, IsCompact (K j))
    (hm : ∀ j, ∀ᵐ x ∂μ j, x ∈ K j) (hn : ∀ j, ∀ᵐ x ∂ν j, x ∈ K j)
    {L δ : ℝ} (hL : 0 ≤ L)
    (he : ∀ i, ∀ g : X → ℂ, (∀ x ∈ K i, ‖g x‖ ≤ 1) →
      (∀ x ∈ K i, ∀ y ∈ K i, ‖g x - g y‖ ≤ L * dist x y) →
      ‖(∫ x, g x ∂ν i) - ∫ x, g x ∂μ i‖ ≤ δ)
    (f : (I → X) → ℂ) (hb : ∀ x, (∀ j, x j ∈ K j) → ‖f x‖ ≤ 1)
    (hl : ∀ x, (∀ j, x j ∈ K j) → ∀ y, (∀ j, y j ∈ K j) →
      ‖f x - f y‖ ≤ L * dist x y) :
    ‖(∫ x, f x ∂Measure.pi ν) - ∫ x, f x ∂Measure.pi μ‖ ≤ Fintype.card I * δ := by
  let mix (T : Finset I) (i : I) := if i ∈ T then ν i else μ i
  letI hp (T : Finset I) (i : I) : IsProbabilityMeasure (mix T i) := by
    unfold mix
    split <;> infer_instance
  have hmix (T : Finset I) (i : I) : ∀ᵐ x ∂mix T i, x ∈ K i := by
    unfold mix
    split
    · exact hn i
    · exact hm i
  let value (ρ : I → Measure X) := ∫ x, f x ∂Measure.pi ρ
  have step (T : Finset I) : ‖value (mix T) - value μ‖ ≤ T.card * δ := by
    induction T using Finset.induction_on with
    | empty =>
      rw [show mix ∅ = μ from funext fun i => by simp [mix]]
      simp
    | @insert i T hi ih =>
      have heq (j) (hj : j ≠ i) : mix T j = mix (insert i T) j := by simp [mix,hj]
      have htest : ‖value (mix (insert i T)) - value (mix T)‖ ≤ δ := by
        apply replace_one (mix T) (mix (insert i T)) i heq K hc (hmix _) (hmix _) hL _ f hb hl
        simpa only [mix, mem_insert_self, if_true, if_neg hi] using he i
      refine (norm_sub_le_norm_sub_add_norm_sub _ (value (mix T)) _).trans ?_
      rw [card_insert_of_notMem hi, Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_comm _ δ]
      exact add_le_add htest ih
  have hv : mix univ = ν := funext fun i => by simp [mix]
  simpa only [hv,card_univ] using step univ

end Lipschitz

section Atomic
variable [MeasurableSingletonClass X]

def points {A : Type*} [Fintype A] (z : A → X) (p : A → ℝ) : Measure X :=
  ∑ a, ENNReal.ofReal (p a) • Measure.dirac (z a)

private theorem points_apply {A : Type*} [Fintype A] (z : A → X) (p : A → ℝ) (s : Set X) :
    points z p s = ∑ a, if z a ∈ s then ENNReal.ofReal (p a) else 0 := by
  rw [points, Measure.finset_sum_apply]
  exact sum_congr rfl fun a _ => by
    by_cases ha : z a ∈ s <;> simp [Measure.smul_apply,Measure.dirac_apply,ha]

private theorem points_prob {A : Type*} [Fintype A] (z : A → X) (p : A → ℝ)
    (hp : ∀ a, 0 ≤ p a) (ht : ∑ a, p a = 1) : IsProbabilityMeasure (points z p) := by
  constructor
  simp only [points_apply, Set.mem_univ, if_true]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun a _ => hp a), ht, ENNReal.ofReal_one]

private theorem points_ae {A : Type*} [Fintype A] (z : A → X) (p : A → ℝ)
    (K : Set X) (hk : ∀ a, z a ∈ K) : ∀ᵐ y ∂points z p, y ∈ K := by
  simp [ae_iff,points_apply,hk]

theorem points_integral {A : Type*} [Fintype A] (z : A → X) (p : A → ℝ)
    (hp : ∀ a, 0 ≤ p a) (g : X → ℂ) :
    (∫ y, g y ∂points z p) = ∑ a, (p a : ℂ) * g (z a) := by
  have hi (a : A) (_ : a ∈ univ) :
      Integrable g (ENNReal.ofReal (p a) • Measure.dirac (z a)) :=
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  rw [points, integral_finset_sum_measure hi]
  exact sum_congr rfl fun a _ => by
    rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (hp a), Complex.real_smul]

theorem atomic_pi {A : I → Type*} [∀ i, Fintype (A i)] (z : ∀ i, A i → X)
    (p : ∀ i, A i → ℝ) (hp : ∀ i a, 0 ≤ p i a) (ht : ∀ i, ∑ a, p i a = 1) :
    Measure.pi (fun i => points (z i) (p i)) =
      points (fun a : ∀ i, A i => fun i => z i (a i)) (fun a => ∏ i, p i (a i)) := by
  letI hprob (i : I) := points_prob (z i) (p i) (hp i) (ht i)
  refine Measure.pi_eq fun s _ => ?_
  simp only [points_apply, Set.mem_univ_pi]
  rw [Fintype.prod_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [Fintype.prod_ite_zero, ENNReal.ofReal_prod_of_nonneg (fun i _ => hp i (a i))]

end Atomic

section Discrete
open GlobalSieve AmbientTile

variable {J C : Type*} [Fintype J]
  {F : Type} [Field F] [NumberField F] {b : Module.Basis J ℤ (𝓞 F)}
  {P : Family J C} {H W cap X₀ ε : ℝ} {S : C → Finset (𝓞 F)} {w : C → 𝓞 F → ℝ}

/-- A joint complex test of any finite list of independently sampled labels.
The same label may occur more than once. All regularity assumptions are
restricted to the product of the given compact sets. -/
theorem approximate (G : Discrete b P H W cap X₀ ε S w) (hx : 1 ≤ X₀) (label : I → C)
    {η L : ℝ} (hη : 0 < η) (hL : 0 ≤ L)
    (Z : (I → J → ℝ) → ℂ) (hZ : ∀ y, (∀ i, y i ∈ P.Z (label i)) → ‖Z y‖ ≤ 1)
    (hl : ∀ y, (∀ i, y i ∈ P.Z (label i)) → ∀ z, (∀ i, z i ∈ P.Z (label i)) →
      ‖Z y - Z z‖ ≤ L * dist y z) :
    ‖(∑ x : ∀ i, ↥(S (label i)), ((∏ i, w (label i) (x i) : ℝ) : ℂ) *
       Z (fun i => scaled b H (x i))) - ∫ y, Z y ∂Measure.pi (fun i => P.μ (label i))‖ ≤
      Fintype.card I * (2*L*η + ((⌊2*P.R/η⌋₊:ℝ)+1)^Fintype.card J*ε) := by
  let A := fun i => ↥(S (label i))
  let p := fun i (a : A i) => w (label i) a
  let z := fun i (a : A i) => scaled b H a
  let μ := fun i => P.μ (label i)
  let ν := fun i => points (z i) (p i)
  let K := fun i => P.Z (label i)
  have hp (i) (a : A i) : 0 ≤ p i a := (G.atom (label i) a a.property).1.le
  have ht (i) : ∑ a, p i a = 1 := by
    have h := G.total (label i)
    rw [sum_subtype _ (fun x => Iff.rfl)] at h
    exact h
  letI hm (i : I) : IsProbabilityMeasure (μ i) := P.prob (label i)
  letI hn (i : I) : IsProbabilityMeasure (ν i) := points_prob (z i) (p i) (hp i) (ht i)
  have hν (i : I) : ∀ᵐ y ∂ν i, y ∈ K i :=
    points_ae _ _ _ (fun a => (G.valid (label i) a a.property).2.2)
  let δ := 2*L*η + ((⌊2*P.R/η⌋₊:ℝ)+1)^Fintype.card J*ε
  have he (i) (g : (J → ℝ) → ℂ) (hg : ∀ x ∈ K i, ‖g x‖ ≤ 1)
      (hgl : ∀ x ∈ K i, ∀ y ∈ K i, ‖g x - g y‖ ≤ L * dist x y) :
      ‖(∫ x, g x ∂ν i) - ∫ x, g x ∂μ i‖ ≤ δ := by
    have h := GridIntegral.approximate G hx (label i) hη hL g hg hgl
    rw [sum_subtype _ (fun x => Iff.rfl)] at h
    rw [show ν i = points (z i) (p i) from rfl, points_integral _ _ (hp i)]
    exact h
  have h := telescope μ ν K (fun i => P.compact (label i))
    (fun i => GridIntegral.ae_support P (label i)) hν hL he Z hZ hl
  unfold ν at h
  rw [atomic_pi z p hp ht, points_integral _ _ (fun a => prod_nonneg fun i _ => hp i (a i))] at h
  exact h

end Discrete
end ProductIntegral
#print axioms ProductIntegral.telescope
#print axioms ProductIntegral.points_integral
#print axioms ProductIntegral.atomic_pi
#print axioms ProductIntegral.approximate
