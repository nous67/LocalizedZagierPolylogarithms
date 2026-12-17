import CanonicalCount
import FrozenEvidence

/-! The uniform product-test count from elementary data for §6,
the shifted moment estimates in §7 and the real-place data in §8. -/

noncomputable section
open NumberField Finset Real Filter WeightFive.FourierCount
open scoped Classical
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
namespace ArithmeticLocalization.Frequency.Factors
variable {F I : Type} [Field F] [NumberField F] [Fintype I]

open MeasureTheory Lifts
open scoped Topology
variable {ι Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {l : Filter ι} {X : ι → ℝ} {d : ι → MainData.Coeff F}
    {p : ι → Trial F} {g : ι → Space F → ℂ}

structure Inputs (μ : Measure Ω) (l : Filter ι) (X : ι → ℝ) (d : ι → MainData.Coeff F)
    (p : ι → Trial F) (g : ι → Space F → ℂ) where
  J : ℕ
  n : ℕ
  K : ℕ
  r : ℕ
  b : ℝ
  E : ℝ
  B : ℝ
  C : ℝ
  hb : 1 ≤ b
  he : 0 ≤ E
  hc : 0 ≤ C
  pos : 0 < B
  budget : 3*((r:ℝ)*E+1) + 2*exponent J n + 4 ≤ B
  scale : Tendsto X l atTop
  frozen : ∀ᶠ i in l, Nonempty (Frozen (d i) (p i).e J n (X i))
  factors : ∀ᶠ i in l, ∃ T, Nonempty (Blocks (p i) K r (X i) T b E B)
  moments : ∀ᶠ i in l, Canonical.Blocks μ J n K B C (X i) (p i)
  measurable : ∀ᶠ i in l, AEStronglyMeasurable (g i) volume
  decay : ∀ᶠ i in l, ∀ y, ‖g i y‖ ≤ Canonical.envelope C y ^ 3
  convergence : ∀ y, Tendsto (fun i => ((p i).sectionAt y).product - g i y) l (𝓝 0)

theorem geometry (h : Inputs μ l X d p g) :
    ∀ᶠ i in l, (p i).a.Regular ∧
      (p i).Grouped (X i) ((h.r:ℝ)*h.E+1) (exponent h.J h.n) h.B := by
  filter_upwards [h.frozen,h.factors,
    h.scale.eventually (section_six F h.K h.r h.J h.n h.hb h.he le_rfl h.pos.le)]
    with i hf hp h₁
  obtain ⟨T,⟨h₂⟩⟩ := hp
  exact h₁ _ _ T h₂ hf.some

theorem outside (h : Inputs μ l X d p g) : Tendsto (fun i => (p i).outside) l (𝓝 0) :=
  Trial.outside_zero h.scale h.budget ((geometry h).mono fun _ h' => h'.1)
    ((geometry h).mono fun _ h' => h'.2)

def assembly (h : Inputs μ l X d p g) :
    Canonical.Inputs μ l X d p g (fun _ _ a => a.Regular) where
  J := h.J
  n := h.n
  Δ := (h.r:ℝ)*h.E+1
  groups := exponent h.J h.n
  B := h.B
  K := h.K
  C := h.C
  pos := h.pos
  hk := Nat.cast_nonneg _
  hc := h.hc
  budget := h.budget
  scale := h.scale
  arithmetic := by
    filter_upwards [h.frozen,h.factors,h.scale.eventually (eventually_gt_atTop 0),
      (tendsto_log_atTop.comp h.scale).eventually (eventually_ge_atTop 1)] with i hf hp hx hl
    obtain ⟨T,⟨h₂⟩⟩ := hp
    obtain ⟨ha,hb⟩ := hf.some.allowed hx hl
    exact ⟨ha,hb,h₂.norms hx⟩
  shape := by
    filter_upwards [h.factors,geometry h] with i hp hg
    obtain ⟨T,⟨h₂⟩⟩ := hp
    exact ⟨h₂.shape,hg.1⟩
  grouped := (geometry h).mono fun _ h' => h'.2
  blocks := h.moments
  measurable := h.measurable
  decay := h.decay
  convergence := h.convergence

def estimates (h : Inputs μ l X d p g) : Estimates l X d p g :=
  Canonical.estimatesOfRegular (assembly h) ((geometry h).mono fun _ h' => h'.1)

theorem uniform (h : Inputs μ (comap X atTop) X d p g) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ x in atTop, ∀ i, X i = x →
      ‖(p i).count - MainData.series (d i) * ∫ y, g i y‖ < ε :=
  uniform_count (estimates h) he

end ArithmeticLocalization.Frequency.Factors
#print axioms ArithmeticLocalization.Frequency.Factors.geometry
#print axioms ArithmeticLocalization.Frequency.Factors.outside
#print axioms ArithmeticLocalization.Frequency.Factors.estimates
#print axioms ArithmeticLocalization.Frequency.Factors.uniform
