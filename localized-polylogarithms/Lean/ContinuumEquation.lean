import ContinuumUniform

/-!
# Marginal identities and strict positivity on a solution measure

The solution measure can be singular relative to the box measure.
Each signed marginal identity concerns just two live supports. Padded
slots vanish only on the box almost everywhere, so the solution-side
sum explicitly discards them rather than pulling a null set back.
-/
noncomputable section
open MeasureTheory Finset Filter MarginalControl
open Function (update)
open scoped Classical
namespace Continuum
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 200000

variable {I Ω : Type} [Fintype I] [MeasurableSpace Ω]
    {k : ℕ} {X : Fin k → Type} [∀ i, MeasurableSpace (X i)]

/-- Signed marginal formula tested against products of functions of the
respective supports. The two integrability assertions are included to
give the formula its ordinary Lebesgue meaning. -/
def Equation (μ : ∀ i, Measure (X i)) (live : I → Prop) (dep : Fin k → I → Prop)
    (K : (∀ j, X j) → I → I → ℝ) (ν : Measure Ω) (p : Ω → ∀ j, X j) (f : Ω → I → ℝ) : Prop :=
  ∀ a b, live a → live b → ∀ u v : (∀ j, X j) → ℝ,
    MemLp u 2 (Measure.pi μ) → MemLp v 2 (Measure.pi μ) →
    (∀ j, ¬dep j a → ∀ z t, u (update z j t) = u z) →
    (∀ j, ¬dep j b → ∀ z t, v (update z j t) = v z) →
      Integrable (fun w => (f w a * u (p w)) * (f w b * v (p w))) ν ∧
      Integrable (fun z => K z a b * (u z * v z)) (Measure.pi μ) ∧
      (∫ w, (f w a * u (p w)) * (f w b * v (p w)) ∂ν) =
        ∫ z, K z a b * (u z * v z) ∂Measure.pi μ

variable {μ : ∀ i, Measure (X i)} {live : I → Prop} {dep : Fin k → I → Prop}
    {v : (∀ j, X j) → I → ℝ} {ν : Measure Ω} {p : Ω → ∀ j, X j}
    {f : Ω → I → ℝ} {K : (∀ j, X j) → I → I → ℝ}

omit [Fintype I] in
theorem Equation.pair (h : Equation μ live dep K ν p f) (hv : Centered μ live dep v)
    (a b : I) :
    let F := fun w i => f w i * (if live i then v (p w) i else 0)
    Integrable (fun w => F w a * F w b) ν ∧
    Integrable (fun z => K z a b * (v z a * v z b)) (Measure.pi μ) ∧
    (∫ w, F w a * F w b ∂ν) = ∫ z, K z a b * (v z a * v z b) ∂Measure.pi μ := by
  dsimp only
  by_cases he : live a ∧ live b
  · simp only [if_pos he.1,if_pos he.2]
    exact h a b he.1 he.2 _ _ (hv.sq a) (hv.sq b)
      (fun j => hv.free j a) (fun j => hv.free j b)
  have hz : (fun z => K z a b * (v z a * v z b)) =ᵐ[Measure.pi μ] 0 := by
    filter_upwards [hv.pad] with z hpad
    rcases not_and_or.mp he with ha|hb
    · simp [hpad a ha]
    · simp [hpad b hb]
  have hi := (integrable_zero _ _ _).congr hz.symm
  rw [integral_congr_ae hz]
  rcases not_and_or.mp he with ha|hb
  · simp [ha,hi]
  · simp [hb,hi]

theorem Equation.square (h : Equation μ live dep K ν p f) (hv : Centered μ live dep v) :
    let F := fun w => ∑ i, f w i * (if live i then v (p w) i else 0)
    Integrable (fun w => (F w)^2) ν ∧
    (∫ w, (F w)^2 ∂ν) = ∫ z, quadratic (K z) (v z) ∂Measure.pi μ := by
  simp only [sq,sum_mul_sum,quadratic]
  have hw (a) := integrable_finset_sum univ fun b _ => (h.pair hv a b).1
  have hz (a) := integrable_finset_sum univ fun b _ => (h.pair hv a b).2.1
  refine ⟨integrable_finset_sum univ fun a _ => hw a,?_⟩
  rw [integral_finset_sum _ (fun a _ => hw a),integral_finset_sum _ (fun a _ => hz a)]
  refine sum_congr rfl fun a _ => ?_
  rw [integral_finset_sum _ (fun b _ => (h.pair hv a b).1),
    integral_finset_sum _ (fun b _ => (h.pair hv a b).2.1)]
  exact sum_congr rfl fun b _ => (h.pair hv a b).2.2

theorem Equation.positive (h : Equation μ live dep K ν p f) (hv : Centered μ live dep v)
    (hinj : (∀ᵐ w ∂ν, ∑ i, f w i * (if live i then v (p w) i else 0) = 0) →
      (∫ z, sizeSq (v z) ∂Measure.pi μ) = 0)
    (hp : 0 < ∫ z, sizeSq (v z) ∂Measure.pi μ) :
    0 < ∫ z, quadratic (K z) (v z) ∂Measure.pi μ := by
  obtain ⟨hi,he⟩ := h.square hv
  rw [← he]
  have hn : 0 ≤ (fun w => (∑ i, f w i * (if live i then v (p w) i else 0))^2) :=
    fun _ => sq_nonneg _
  apply lt_of_le_of_ne (integral_nonneg hn)
  intro hz
  apply hp.ne' (hinj _)
  filter_upwards [(integral_eq_zero_iff_of_nonneg hn hi).mp hz.symm] with w hw
  exact sq_eq_zero_iff.mp hw

end Continuum
#print axioms Continuum.Equation.pair
#print axioms Continuum.Equation.square
#print axioms Continuum.Equation.positive
