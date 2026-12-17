import FreeInverse

/-! Uniform inputs to §6. The supports, drawn factors and weights are
finite and may all vary. E is the loss exponent of one position. -/

noncomputable section
open NumberField Finset Real Filter WeightFive.FourierCount
open scoped Classical
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
namespace ArithmeticLocalization.Frequency.Factors
variable {F I : Type} [Field F] [NumberField F] [Fintype I]

open Lifts

structure Free (x : Draw F) (a : 𝓞 F) (K r : ℕ) (Y X T b E : ℝ) where
  label : Type
  [finite : Fintype label]
  D : label → Draw F
  law : Laws D b T (log X) E
  rep : Represents x D
  lower : 3*shortLength K ≤ Fintype.card label
  upper : Fintype.card label ≤ r
  balance : Balanced a Y b T (Fintype.card label)
  size : Lifts.norm a ≤ X^(K:ℝ)

attribute [instance] Free.finite

structure Blocks (p : Trial F) (K r : ℕ) (X T b E B : ℝ) where
  pos : 0 < p.a.Y
  scale : 1 ≤ T
  volume : X ≤ T^Module.finrank ℚ F
  big : X^(7*(K:ℝ)+5) ≤ p.a.Y^Module.finrank ℚ F
  shape : p.a = Canonical.full p.e ((log X)^B) p.a.Y
  x : Free p.x p.e.a K r p.a.Y X T b E
  y : Free p.y p.e.b K r p.a.Y X T b E
  z : Free p.z p.e.c K r p.a.Y X T b E

variable {b T X E Δ B Y : ℝ} {K r : ℕ} {p : Trial F} {a : 𝓞 F} {x : Draw F}

theorem Free.squares (h : Free x a K r Y X T b E) (hy : 0 < Y) (ht : 1 ≤ T)
    (hl : 1 ≤ log X) (he : 0 ≤ E) (hc : b^Module.finrank ℚ F ≤ log X) (hΔ : (r:ℝ)*E+1 ≤ Δ) :
    Trial.Atom x ((log X)^Δ * Lifts.norm a / Y^Fintype.card (Axis F)) ∧
    Trial.Atom x ((log X)^Δ * X^(K:ℝ) / Y^Fintype.card (Axis F)) :=
  two_atoms h.balance hy (zero_lt_one.trans_le ht) hl he h.upper hc hΔ h.size
    (h.rep.atom h.law.separate h.law.atoms)

theorem reduce (F : Type) [Field F] [NumberField F] (K r : ℕ) (B : ℝ)
    (hb : 1 ≤ b) (he : 0 ≤ E) (hΔ : (r:ℝ)*E+1 ≤ Δ) :
    ∀ᶠ X : ℝ in atTop, ∀ (p : Trial F) (T : ℝ), Blocks p K r X T b E B →
      Pointwise p K Δ B X (X^(K:ℝ)) := by
  filter_upwards [eventually_ge_atTop 1, tendsto_log_atTop.eventually (eventually_ge_atTop 1),
    tendsto_log_atTop.eventually (eventually_ge_atTop (b^Module.finrank ℚ F)), log_power Δ,
    tendsto_log_atTop.eventually (eventually_ge_atTop (Inverse.cost F (radius F b r)))]
    with X hx hl hc hP hw p T h
  obtain ⟨hy,hy'⟩ := h.y.squares h.pos h.scale hl he hc hΔ
  obtain ⟨hz,hz'⟩ := h.z.squares h.pos h.scale hl he hc hΔ
  refine ⟨h.pos,h.big,h.shape,?_,?_,hy,hz,hy',hz'⟩
  · intro a ha
    simp only [mem_insert,mem_singleton] at ha
    rcases ha with rfl|rfl
    · exact h.y.size
    · exact h.z.size
  · exact approximate hx hl he h.scale h.volume h.pos hb hΔ hP hw h.x.size h.x.law
      h.x.rep h.x.balance h.x.lower h.x.upper

end ArithmeticLocalization.Frequency.Factors
#print axioms ArithmeticLocalization.Frequency.Factors.reduce
