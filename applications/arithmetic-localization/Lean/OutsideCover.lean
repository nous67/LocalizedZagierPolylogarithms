import OutsideEnergy

/-! The end of §6. Large points outside the full arcs need only be
covered by groups with the local mean squares (31). The groups may
overlap and the two multiplicity factors cancel exactly. -/
noncomputable section
open Finset NumberField
open scoped Classical
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 240000

namespace ArithmeticLocalization.Frequency
variable {F : Type} [Field F] [NumberField F]
    {I q : Ideal (𝓞 F)} {V : Finset (Ideal (𝓞 F))}

open WeightFive.FourierCount TorusCharacter TorusSum MeasureTheory Filter Topology


open Real ArcAssembly

namespace Trial
variable (p : Trial F)

def low (X Z : ℝ) := {t | ‖p.first t‖^2 ≤ 1 / (X * Z^2)}

theorem low_measurable (X Z : ℝ) : MeasurableSet (p.low X Z) :=
  (isClosed_le ((show Continuous p.first from continuous_poly _ _ _).norm.pow 2)
    continuous_const).measurableSet

structure Cover (X Z U R : ℝ) where
  ι : Type
  [size : Fintype ι]
  S : ι → Set (Torus F)
  measurable : ∀ i, MeasurableSet (S i)
  covers : ∀ᵐ t ∂prob (Axis F), t ∈ p.a.region ∨ t ∈ p.low X Z ∨ ∃ i, t ∈ S i
  D : ι → ℝ
  E : ι → ℝ
  left : ∀ i, 0 < D i
  right : ∀ i, 0 < E i
  large : ∀ i, ∀ᵐ t ∂(prob (Axis F)).restrict (S i),
    ‖p.first t‖^2 ≤ U / (D i * E i * R)
  second : ∀ i, p.area p.second (S i) ≤ U * D i
  third : ∀ i, p.area p.third (S i) ≤ U * E i
  y : Atom p.y (U * Z / p.weight)
  z : Atom p.z (U * Z / p.weight)

attribute [instance] Cover.size

variable {X Z U R : ℝ}

theorem below (h : p.a.Regular) (hx : 0 < X) (hz : 0 < Z) (hu : 0 ≤ U)
    (c : p.Cover X Z U R) :
    p.weight * (∫ t in p.low X Z, ‖p.integrand t‖ ∂prob (Axis F)) ≤ U / √X := by
  have hn := mul_ne_zero_iff.mp p.e.ne
  have hm := mul_ne_zero_iff.mp hn.1
  have hs : ∀ᵐ t ∂(prob (Axis F)).restrict (p.low X Z), ‖p.first t‖^2 ≤ 1 / (X * Z^2) :=
    ae_restrict_mem (p.low_measurable X Z)
  refine (p.local_bound h (by positivity) (by positivity : 0 ≤ U*Z) hs
    (p.global hm.2 h (by positivity) c.y _) (p.global hn.2 h (by positivity) c.z _)).trans ?_
  rw [Real.sqrt_le_iff]
  refine ⟨by positivity,?_⟩
  rw [div_pow, Real.sq_sqrt hx.le]
  exact le_of_eq (by field_simp)

theorem group (h : p.a.Regular) (hu : 0 ≤ U) (hr : 0 < R)
    (c : p.Cover X Z U R) (i : c.ι) :
    p.weight * (∫ t in c.S i, ‖p.integrand t‖ ∂prob (Axis F)) ≤ √(U^3/R) := by
  have hd := c.left i
  have he := c.right i
  refine (p.local_bound h (by positivity) (by positivity) (c.large i)
    (c.second i) (c.third i)).trans ?_
  exact Real.sqrt_le_sqrt (le_of_eq (by field_simp))

theorem outside_bound (h : p.a.Regular) (hx : 0 < X) (hz : 0 < Z) (hu : 0 ≤ U)
    (hr : 0 < R) (c : p.Cover X Z U R) :
    ‖p.outside‖ ≤ U / √X + Fintype.card c.ι * √(U^3/R) := by
  let S : Option c.ι → Set (Torus F)
    | none => p.low X Z
    | some i => c.S i
  let b : Option c.ι → ℝ
    | none => U / √X
    | some _ => √(U^3/R)
  have hs (i) : MeasurableSet (S i) := by
    cases i with
    | none => exact p.low_measurable X Z
    | some i => exact c.measurable i
  have hc : ∀ᵐ t ∂prob (Axis F), t ∈ p.a.region ∨ ∃ i, t ∈ S i := by
    filter_upwards [c.covers] with t ht
    rcases ht with h₁|h₂|⟨i,hi⟩
    · exact Or.inl h₁
    · exact Or.inr ⟨none,h₂⟩
    · exact Or.inr ⟨some i,hi⟩
  have hp := p.positive h
  have hi : Integrable p.integrand (prob (Axis F)) :=
    p.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hv (i) : (∫ t in S i, ‖p.integrand t‖ ∂prob (Axis F)) ≤ b i / p.weight := by
    rw [le_div_iff₀' hp]
    cases i with
    | none => exact p.below h hx hz hu c
    | some i => exact p.group h hu hr c i
  have bound := cover_sum hi (p.a.compact_region h).measurableSet S hs hc _ hv
  rw [← sum_div, le_div_iff₀' hp] at bound
  rw [outside, norm_smul, Real.norm_eq_abs, abs_of_pos hp]
  simpa only [Fintype.sum_option, b, sum_const, card_univ, nsmul_eq_mul] using bound

end Trial
end ArithmeticLocalization.Frequency
#print axioms ArithmeticLocalization.Frequency.Trial.outside_bound
