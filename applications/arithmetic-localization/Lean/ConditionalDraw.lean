import UniformCount
import DenseCounts

/-! Conditioning on three independent block events. A block outcome
may itself be an entire tuple of position labels. The product of
prescribed factors is constant on that event. -/
noncomputable section
open Filter Topology NumberField Finset WeightFive.FourierCount MeasureTheory
open scoped Classical
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 250000

namespace ArithmeticLocalization.Condition
open Frequency
variable {F : Type} [Field F] [NumberField F] {Z : Type*} [TopologicalSpace Z]

structure Block (F : Type) [Field F] where
  ι : Type
  [size : Fintype ι]
  prob : ι → ℝ
  nonneg : ∀ i, 0 ≤ prob i
  total : ∑ i, prob i = 1
  event : Finset ι
  possible : 0 < ∑ i ∈ event, prob i
  full : ι → 𝓞 F
  fixed : 𝓞 F
  free : ↥event → 𝓞 F
  split : ∀ i : ↥event, full i = fixed * free i

attribute [instance] Block.size

namespace Block
variable (x : Block F)

def mass := ∑ i ∈ x.event, x.prob i

def cond (i : ↥x.event) := x.prob i / x.mass

omit [NumberField F] in
theorem total_cond : ∑ i, x.cond i = 1 := by
  unfold cond
  rw [← sum_div, sum_coe_sort]
  exact div_self x.possible.ne'

def test (f : ↥x.event → ℝ) : Draw F :=
  ⟨↥x.event, x.free, fun i => ((x.cond i * f i : ℝ) : ℂ)⟩

end Block

structure Data (F : Type) [Field F] [NumberField F] (Z : Type*) where
  a : Arcs F
  positive : 0 < a.Y
  d : MainData.Coeff F
  e : MainData.Coeff F
  x : Block F
  y : Block F
  z : Block F
  left : e.a = d.a * x.fixed
  middle : e.b = d.b * y.fixed
  right : e.c = d.c * z.fixed
  point : x.ι → y.ι → z.ι → Z

namespace Data
variable (p : Data F Z)

def solves (i : p.x.ι) (j : p.y.ι) (k : p.z.ι) :=
  p.d.a * p.x.full i + p.d.b * p.y.full j + p.d.c * p.z.full k = 0

def eventMass := ∑ i ∈ p.x.event, ∑ j ∈ p.y.event, ∑ k ∈ p.z.event,
  p.x.prob i * p.y.prob j * p.z.prob k

omit [TopologicalSpace Z] in
theorem mass_eq : p.eventMass = p.x.mass * p.y.mass * p.z.mass := by
  simp only [eventMass, Block.mass, ← mul_sum, ← sum_mul]

omit [TopologicalSpace Z] in
theorem possible : 0 < p.eventMass := by
  rw [mass_eq]
  exact mul_pos (mul_pos p.x.possible p.y.possible) p.z.possible

def scale := p.a.Y ^ Fintype.card (Axis F)

/-- The actual scaled conditional expectation, normalized by the probability
of the entire prescription before imposing the equation. -/
def count : C(Z,ℝ) →ₗ[ℝ] ℝ where
  toFun f := p.scale * ((∑ i ∈ p.x.event, ∑ j ∈ p.y.event, ∑ k ∈ p.z.event,
    if p.solves i j k then p.x.prob i * p.y.prob j * p.z.prob k * f (p.point i j k)
    else 0) / p.eventMass)
  map_add' f g := by
    simp only [ContinuousMap.add_apply, mul_add, ite_add_zero, sum_add_distrib, add_div]
  map_smul' r f := by
    simp only [ContinuousMap.smul_apply, RingHom.id_apply, smul_eq_mul]
    rw [mul_left_comm r, ← mul_div_assoc r]
    congr 2
    simp only [mul_sum]
    refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => ?_
    split_ifs <;> ring

theorem pos : BernsteinCount.Positive p.count := by
  intro f hf
  have hh : 0 < p.scale := pow_pos p.positive _
  refine mul_nonneg hh.le (div_nonneg (sum_nonneg fun i _ => sum_nonneg fun j _ =>
    sum_nonneg fun k _ => ?_) p.possible.le)
  split_ifs
  · exact mul_nonneg (mul_nonneg (mul_nonneg (p.x.nonneg _) (p.y.nonneg _))
      (p.z.nonneg _)) (hf _)
  exact le_rfl

omit [TopologicalSpace Z] in
theorem equation (i : ↥p.x.event) (j : ↥p.y.event) (k : ↥p.z.event) :
    p.solves i j k ↔ p.e.a * p.x.free i + p.e.b * p.y.free j + p.e.c * p.z.free k = 0 := by
  rw [solves, p.x.split i, p.y.split j, p.z.split k, p.left, p.middle, p.right]
  simp only [mul_assoc]

structure ProductTest (f : C(Z,ℝ)) where
  u : ↥p.x.event → ℝ
  v : ↥p.y.event → ℝ
  w : ↥p.z.event → ℝ
  factors : ∀ (i : ↥p.x.event) (j : ↥p.y.event) (k : ↥p.z.event), f (p.point i j k) = u i * v j * w k

def trial {f : C(Z,ℝ)} (t : p.ProductTest f) : Trial F :=
  ⟨p.e,p.a,p.x.test t.u,p.y.test t.v,p.z.test t.w⟩

theorem expand {f : C(Z,ℝ)} (t : p.ProductTest f) :
    (p.count f : ℂ) = (p.trial t).count := by
  change ((p.scale * ((∑ i ∈ p.x.event, ∑ j ∈ p.y.event, ∑ k ∈ p.z.event,
    if p.solves i j k then p.x.prob i * p.y.prob j * p.z.prob k * f (p.point i j k)
    else 0) / p.eventMass) : ℝ) : ℂ) = _
  rw [Complex.ofReal_mul, Trial.count, Complex.real_smul, mass_eq,
    ← sum_coe_sort p.x.event]
  congr 1
  rw [sum_div, Complex.ofReal_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_coe_sort p.y.event, sum_div, Complex.ofReal_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [← sum_coe_sort p.z.event, sum_div, Complex.ofReal_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [p.equation i j k, t.factors i j k]
  dsimp only [trial, Block.test, Block.cond]
  split_ifs <;> push_cast <;> ring

end Data
end ArithmeticLocalization.Condition
#print axioms ArithmeticLocalization.Condition.Data.pos
#print axioms ArithmeticLocalization.Condition.Data.expand
