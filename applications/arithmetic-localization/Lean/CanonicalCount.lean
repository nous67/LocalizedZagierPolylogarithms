import UniformCount
import TraceIntegral
import BlockLength
import SectionMoments

/-! The explicit full-arc choice for the uniform counting theorem.
These hypotheses suffice to construct Frequency.Estimates, including
the geometric, integrability and primitive moment fields. -/
noncomputable section
open Filter Finset NumberField Real TorusExact TraceLift
open scoped Classical Topology
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 220000
namespace ArithmeticLocalization.Frequency.Canonical
variable {F : Type} [Field F] [NumberField F] {L Y : ℝ} {e : MainData.Coeff F}
    {q : Ideal (𝓞 F)} {b : Space F}

open MeasureTheory Euler SingularProduct LocalEuler

def envelope (C : ℝ) (b : Space F) := C * ArcHeight.volume F b ^ (-(1:ℝ) / 2)

variable {ι Ω : Type*} [MeasurableSpace Ω]
    {l : Filter ι} {X : ι → ℝ} {d : ι → MainData.Coeff F}
    {p : ι → Trial F} {g : ι → Space F → ℂ}

/-- The block evidence only concerns the sublevel set of trace height
at issue. It can depend on every parameter, including the offset. -/
def Blocks (μ : Measure Ω) (J n : ℕ) (K B C X : ℝ) (p : Trial F) :=
  ∀ b : Space F, ArcHeight.volume F b ≤ (log X)^B →
    let s := p.sectionAt b
    ∀ x ∈ ({s.x,s.y,s.z} : Finset (Draw F)),
      Avoids x (primesUpTo F ((log X)^B) ∪ support F p.e) ∧
      Nonempty (BlockBounds μ x (InRange X K (rangeBound J n B)) (log X) (envelope C b))

structure Inputs (μ : Measure Ω) (l : Filter ι) (X : ι → ℝ) (d : ι → MainData.Coeff F)
    (p : ι → Trial F) (g : ι → Space F → ℂ)
    (geometry : ℝ → ℝ → Arcs F → Prop := fun K X a => X^(6*K+4) ≤ a.Y) where
  J : ℕ
  n : ℕ
  Δ : ℝ
  groups : ℝ
  B : ℝ
  K : ℝ
  C : ℝ
  pos : 0 < B
  hk : 0 ≤ K
  hc : 0 ≤ C
  budget : 3*Δ + 2*groups + 4 ≤ B
  scale : Tendsto X l atTop
  arithmetic : ∀ᶠ i in l, Allowed F J n (X i) (d i) (p i).e ∧
    support F (p i).e ⊆ primesUpTo F (X i) ∧ size (p i).e ≤ (X i)^(3*K)
  shape : ∀ᶠ i in l, (p i).a = full (p i).e ((log (X i))^B) (p i).a.Y ∧
    geometry K (X i) (p i).a
  grouped : ∀ᶠ i in l, (p i).Grouped (X i) Δ groups B
  blocks : ∀ᶠ i in l, Blocks μ J n K B C (X i) (p i)
  measurable : ∀ᶠ i in l, AEStronglyMeasurable (g i) volume
  decay : ∀ᶠ i in l, ∀ b, ‖g i b‖ ≤ envelope C b ^ 3
  convergence : ∀ b, Tendsto (fun i => ((p i).sectionAt b).product - g i b) l (𝓝 0)

variable {μ : Measure Ω}

/-- The center calculation only uses regularity. Its proof can use
trace separation or the older integer-annihilator estimate. -/
def estimatesOfRegular {geometry : ℝ → ℝ → Arcs F → Prop}
    (h : Inputs μ l X d p g geometry) (hr : ∀ᶠ i in l, (p i).a.Regular) :
    Estimates l X d p g where
  J := h.J
  n := h.n
  Δ := h.Δ
  groups := h.groups
  B := h.B
  height := ArcHeight.volume F
  M := envelope h.C
  scale := h.scale
  positive := h.pos
  budget := h.budget
  height_pos := fun b => zero_lt_one.trans_le (ArcHeight.volume_one F b)
  allowed := h.arithmetic.mono fun _ ha => ha.1
  regular := hr
  grouped := h.grouped
  moments := by
    filter_upwards [h.arithmetic, h.shape, h.blocks, h.scale.eventually
      (valid_from_transforms (F := F) μ h.hk h.J h.n h.B),
      (tendsto_log_atTop.comp h.scale).eventually (eventually_gt_atTop 0)]
      with i ha hs hb hv hl b
    have hL := Real.rpow_pos_of_pos (show 0 < log (X i) from hl) h.B
    apply hv (d i) (p i).e ha.1 ha.2.1 ha.2.2
    · change CenterFamily.Candidates _ ((p i).a.selected b) _ _ _
      rw [hs.1]
      exact candidates hL b
    · rintro ⟨q,hq⟩
      change q ∈ (p i).a.selected b at hq
      rw [hs.1] at hq
      exact hb b (bound (mem_filter.mp hq).2)
  includes := by
    intro b
    filter_upwards [h.shape, (tendsto_log_atTop.comp h.scale).eventually
      (eventually_gt_atTop 0)] with i hs hl q hq hn
    rw [hs.1]
    exact includes (Real.rpow_pos_of_pos hl h.B) hq hn
  nonneg := fun b => mul_nonneg h.hc
    (Real.rpow_nonneg (zero_le_one.trans (ArcHeight.volume_one F b)) _)
  integrable := integrable F _
  measurable := h.measurable
  decay := h.decay
  compact_limit := h.convergence

def estimates (h : Inputs μ l X d p g) : Estimates l X d p g :=
  estimatesOfRegular h (by
    filter_upwards [h.arithmetic, h.shape, h.scale.eventually (eventual F h.pos.le h.K)]
      with i ha hs he
    rw [hs.1]
    exact he _ _ ha.2.2 hs.2)

theorem uniform (h : Inputs μ (comap X atTop) X d p g) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ x in atTop, ∀ i, X i = x →
      ‖(p i).count - MainData.series (d i) * ∫ b, g i b‖ < ε :=
  uniform_count (estimates h) he

end ArithmeticLocalization.Frequency.Canonical
#print axioms ArithmeticLocalization.Frequency.Canonical.estimatesOfRegular
#print axioms ArithmeticLocalization.Frequency.Canonical.estimates
#print axioms ArithmeticLocalization.Frequency.Canonical.uniform
