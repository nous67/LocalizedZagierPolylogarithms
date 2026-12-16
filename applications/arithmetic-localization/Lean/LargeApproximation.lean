import GcdGroups

/-! Reducing the entire outside estimate to the pointwise inverse
estimate (30), atom bounds and a divisor count. Only points outside
the full arcs require witnesses. -/
noncomputable section
open NumberField Finset WeightFive.FourierCount TorusMultiply TraceCenter
open scoped Classical
set_option maxHeartbeats 2100000
namespace ArithmeticLocalization.Frequency.Lifts
variable {F : Type} [Field F] [NumberField F] {A : 𝓞 F} {Y H : ℝ}
    {β γ : Space F} {u v : F}

open MeasureTheory Real
variable {p : Trial F} {X Z U R : ℝ}

/-- The approximation part of (30). -/
def Approx (p : Trial F) (X Z U H : ℝ) :=
  ∀ α ∉ p.a.region, α ∉ p.low X Z → ∃ θ β,
    α = TorusBox.scaled (center F θ) p.a.Y β ∧ ArcHeight.size F θ β ≤ H ∧
    ‖p.first α‖^2 * ArcHeight.size F θ β ≤ U * Ideal.absNorm (ArcHeight.divisor F θ p.e.a)

def indexes (p : Trial F) := labels p.e.b ×ˢ labels p.e.c

structure Evidence (p : Trial F) (X Z U R H : ℝ) : Prop where
  pos : 0 < p.a.Y
  shape : p.a = Canonical.full p.e R p.a.Y
  radius : 0 ≤ H
  large : Approx p X Z U H
  gap : ∀ a ∈ ({p.e.b,p.e.c} : Finset (𝓞 F)),
    (2/p.a.Y)^Module.finrank ℚ F * norm a * H^2 < TraceSeparation.constant F
  y : Trial.Atom p.y (U * norm p.e.b / p.weight)
  z : Trial.Atom p.z (U * norm p.e.c / p.weight)
  y' : Trial.Atom p.y (U * Z / p.weight)
  z' : Trial.Atom p.z (U * Z / p.weight)

def cover (h : Evidence p X Z U R H) (hu : 0 ≤ U) (hr : 0 < R) :
    p.Cover X Z U R where
  ι := ↥(indexes p)
  S := fun i => group p H U R i.val.1 i.val.2
  measurable := fun _ => measurable _ _ _ _ _ _
  covers := by
    apply Filter.Eventually.of_forall
    intro α
    by_cases ha : α ∈ p.a.region
    · exact .inl ha
    by_cases hb : α ∈ p.low X Z
    · exact .inr (.inl hb)
    obtain ⟨θ,β,rfl,hh,hf⟩ := h.large α ha hb
    have hbc := mul_ne_zero_iff.mp p.e.ne
    have hne := mul_ne_zero_iff.mp hbc.1
    let i : ↥(indexes p) := ⟨(ArcHeight.divisor F θ p.e.b,ArcHeight.divisor F θ p.e.c),
      mem_product.mpr ⟨mem_labels hne.2 _,mem_labels hbc.2 _⟩⟩
    refine .inr (.inr ⟨i,⟨θ,β,rfl,rfl,rfl,hh⟩,?_⟩)
    have ho : TorusBox.scaled (center F θ) p.a.Y β ∉
        (Canonical.full p.e R p.a.Y).region := by
      rw [← h.shape]
      exact ha
    exact first hr hu ho hf
  D := fun i => Ideal.absNorm i.val.1
  E := fun i => Ideal.absNorm i.val.2
  left := fun i => zero_lt_one.trans_le (Canonical.norm_one
    (label_ne (mem_product.mp i.property).1))
  right := fun i => zero_lt_one.trans_le (Canonical.norm_one
    (label_ne (mem_product.mp i.property).2))
  large := fun i => by
    filter_upwards [ae_restrict_mem (measurable p H U R i.val.1 i.val.2)]
      with α hα using hα.2
  second := fun i => square p (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp p.e.ne).1).2
    (label_ne (mem_product.mp i.property).1) h.pos h.radius (h.gap _ (by simp))
    (measurable _ _ _ _ _ _) second_group hu h.y
  third := fun i => square p (mul_ne_zero_iff.mp p.e.ne).2
    (label_ne (mem_product.mp i.property).2) h.pos h.radius (h.gap _ (by simp))
    (measurable _ _ _ _ _ _) third_group hu h.z
  y := h.y'
  z := h.z'

theorem grouped {Δ B J : ℝ} (hx : 0 < log X) (hz : 0 < Z)
    (h : Evidence p X Z ((log X)^Δ) ((log X)^B) H)
    (hc : ((labels p.e.b).card : ℝ) * (labels p.e.c).card ≤ (log X)^J) :
    p.Grouped X Δ J B := by
  refine ⟨Z,hz,cover h (by positivity) (by positivity),?_⟩
  change (Fintype.card ↥(indexes p) : ℝ) ≤ _
  rwa [Fintype.card_coe, indexes, card_product, Nat.cast_mul]

end ArithmeticLocalization.Frequency.Lifts
#print axioms ArithmeticLocalization.Frequency.Lifts.grouped
