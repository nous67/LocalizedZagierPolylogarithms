import ConditionalDraw

/-! Conditional expectations for arbitrary continuous tests on a compact
parameter and position space. The hypotheses on the product tests are
the remaining analytic and geometric inputs, listed in Frequency.Estimates. -/
noncomputable section
open Filter Topology NumberField Finset WeightFive.FourierCount MeasureTheory
open scoped Classical
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 250000

namespace ArithmeticLocalization.Condition
open Frequency
variable {F : Type} [Field F] [NumberField F] {Z : Type*} [TopologicalSpace Z]

open Euler Density BernsteinCount
variable {ι : Type*} {X : ι → ℝ} {p : ι → Data F Z}
    {I : ι → C(Z,ℝ) →ₗ[ℝ] ℝ}

def singular (p : Data F Z) := value F (support F p.d)

omit [TopologicalSpace Z] in
theorem singular_pos (p : Data F Z) : 0 < singular p :=
  (SingularProduct.numberField F _ (covered F p.d)).positive

def target (p : Data F Z) (I : C(Z,ℝ) →ₗ[ℝ] ℝ) := singular p • I

theorem target_positive (p : Data F Z) {L : C(Z,ℝ) →ₗ[ℝ] ℝ} (h : Positive L) :
    Positive (target p L) := fun f hf => mul_nonneg (singular_pos p).le (h f hf)

/-- The archimedean input is identified separately, with no use of a
discrete count. Test weights can include the test at the prescribed atoms. -/
structure Input (X : ι → ℝ) (p : ι → Data F Z)
    (I : ι → C(Z,ℝ) →ₗ[ℝ] ℝ) (f : C(Z,ℝ)) where
  tests : ∀ i, (p i).ProductTest f
  continuousTerm : ι → Space F → ℂ
  inversion : ∀ i, (∫ b, continuousTerm i b) = (I i f : ℂ)
  estimates : Frequency.Estimates (comap X atTop) X (fun i => (p i).d)
    (fun i => (p i).trial (tests i)) continuousTerm

theorem on_products {f : C(Z,ℝ)} (h : Input X p I f) :
    Converges (comap X atTop) (fun i => (p i).count) (fun i => target (p i) (I i)) f := by
  have hc := count_limit h.estimates
  have he (i : ι) : ((p i).trial (h.tests i)).count -
      MainData.series (p i).d * (∫ b, h.continuousTerm i b) =
      (((p i).count f - target (p i) (I i) f : ℝ) : ℂ) := by
    rw [h.inversion, ← Data.expand, Complex.ofReal_sub]
    change _ = _ - ((singular (p i) * I i f : ℝ) : ℂ)
    rw [Complex.ofReal_mul]
    rfl
  have ht : Tendsto (fun i => (((p i).count f - target (p i) (I i) f : ℝ) : ℂ))
      (comap X atTop) (𝓝 0) := hc.congr' (Eventually.of_forall he)
  simpa [Converges, Function.comp_def] using (Complex.continuous_re.tendsto _).comp ht

variable [CompactSpace Z]

/-- The threshold is uniform in all data indexed by i with X i = x.
The only tests requiring Fourier estimates belong to S. -/
theorem conditional (S : Submonoid C(Z,ℝ))
    (sep : (Algebra.adjoin ℝ (S : Set C(Z,ℝ))).SeparatesPoints)
    (inputs : ∀ f ∈ S, Nonempty (Input X p I f))
    (hp : ∀ᶠ i in comap X atTop, Positive (I i)) {K : ℝ} (hk : 0 ≤ K)
    (hm : ∀ᶠ i in comap X atTop, I i 1 ≤ K)
    (f : C(Z,ℝ)) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ x in atTop, ∀ i, X i = x →
      |(p i).count f - singular (p i) * I i f| < ε := by
  obtain ⟨h⟩ := inputs 1 S.one_mem
  let J := h.estimates.J
  have ht : ∀ᶠ i in comap X atTop, target (p i) (I i) 1 ≤ ceiling F J * K := by
    filter_upwards [h.estimates.allowed, hm, hp] with i hi h₁ h₂
    have hu : singular (p i) ≤ ceiling F J := (bounded F J _ hi.size).2.2
    exact mul_le_mul hu h₁ (h₂ 1 (fun _ => zero_le_one)) (Real.exp_pos _).le
  have hprod (g : C(Z,ℝ)) (hg : g ∈ S) :
      Converges (comap X atTop) (fun i => (p i).count) (fun i => target (p i) (I i)) g :=
    on_products (inputs g hg).some
  have hlim := Density.extend hprod sep (Eventually.of_forall fun i => (p i).pos)
    (hp.mono fun i hi => target_positive (p i) hi) (mul_nonneg (Real.exp_pos _).le hk) ht f
  apply eventually_comap.mp
  have hend := Metric.tendsto_nhds.mp hlim ε he
  simp only [dist_zero_right, Real.norm_eq_abs] at hend
  exact hend

end ArithmeticLocalization.Condition
#print axioms ArithmeticLocalization.Condition.conditional
