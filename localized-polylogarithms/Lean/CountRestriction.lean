import FrozenCount
import KernelAssembly

/-!
# From local packet bounds to injectivity for a paired alphabet

Each frozen elementary fibre may be parametrized separately. Only a
pointwise formula for the solution summands is required. The fibre
sum, the comparison at the paired tuple and the restriction property
are conclusions. The analytic packet bounds and the continuous
coercivity data are still inputs.
-/

noncomputable section
open MeasureTheory Finset NumberField PairTransfer BernsteinCount FrozenCount
open scoped unitInterval
namespace CountRestriction
variable {F : Type*} [Field F] [NumberField F] [DecidableEq (𝓞 F)]
variable {E D : Type*} [Fintype E] [DecidableEq D]

/-- A single fibre, parametrized by its three groups of free tuples.
The constant K rescales a potentially signed test to the unit ball. -/
structure Fibre (F : Type*) [Field F] [NumberField F] [DecidableEq (𝓞 F)]
    (p : E → D) (a : D) (raw signed : E → ℝ) (target tol : ℝ) where
  U : Type
  V : Type
  W : Type
  Z : Type
  I₀ : Type
  P : Type
  Q : Type
  β : Type
  [fu : Fintype U]
  [fv : Fintype V]
  [fw : Fintype W]
  [tz : TopologicalSpace Z]
  [cz : CompactSpace Z]
  [nz : Nonempty Z]
  [fi : Fintype I₀]
  [di : DecidableEq I₀]
  [fp : Fintype P]
  [fq : Fintype Q]
  [mb : MeasurableSpace β]
  ν : Measure β
  [finite : IsFiniteMeasure ν]
  e : Equation F U V W Z
  para : U × V × W ≃ {x // p x = a}
  positive : 0 ≤ mass p raw a
  K : ℝ
  hK : 0 ≤ K
  f : C(Z,ℝ)
  size : ∀ z, |f z| ≤ 1
  coord : I₀ → C(Z,I)
  lip : ∀ z y, (f z - f y)^2 ≤ ∑ i, ((coord i z : ℝ) - (coord i y : ℝ))^2
  R : C(Z,ℝ) →ₗ[ℝ] ℝ
  hR : Positive R
  reference : target = K * R f
  B : ℝ
  bound : R 1 ≤ B
  T : ℝ
  hT : 1 ≤ T
  n : ℕ
  hn : n ≠ 0
  degree : Fintype.card I₀ * T^2 ≤ (n:ℝ)
  precision : K * ((2*B+2)/T) ≤ tol
  summand : ∀ i j l, signed (para (i,j,l)).val =
    if e.A*e.u i + e.B*e.v j = e.C*e.w l then
      mass p raw a * e.scale * e.a i * e.b j * e.c l * K * f (e.point i j l)
    else 0
  data : ∀ k : Grid I₀ n, ∃ (u : U → ℝ) (v : V → ℝ) (w : W → ℝ),
      (∀ i j l, atom coord n k (e.point i j l) = u i*v j*w l) ∧
      ∃ d : e.packets u v w P Q ν,
        Nonempty (Budgets F d (R (atom coord n k)) (1/(T*((n:ℝ)+1)^Fintype.card I₀)))

attribute [local instance] Fibre.fu Fibre.fv Fibre.fw Fibre.tz Fibre.cz Fibre.nz
    Fibre.fi Fibre.di Fibre.fp Fibre.fq Fibre.mb Fibre.finite

variable {p : E → D} {a : D} {raw signed : E → ℝ} {target tol : ℝ}

/-- Exact disintegration over the elementary tuple, before pairing. -/
theorem Fibre.identity (q : Fibre F p a raw signed target tol) :
    mass p signed a = q.K * q.e.count q.f * mass p raw a := by
  rw [KernelAssembly.mass_eq_sum, sum_subtype _ (p := fun x => p x = a) (by simp)]
  rw [← q.para.sum_comp (fun x => signed x.val)]
  simp only [Fintype.sum_prod_type, q.summand, Equation.count, LinearMap.coe_mk,
    AddHom.coe_mk, mul_sum, sum_mul]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun l _ => ?_
  split_ifs <;> ring

theorem Fibre.estimate (q : Fibre F p a raw signed target tol) :
    |mass p signed a - target * mass p raw a| ≤ tol * mass p raw a := by
  have h := FrozenCount.uniform q.e q.ν q.coord q.hn q.R q.hR q.hT q.degree q.bound
    q.data q.f q.size q.lip
  rw [q.identity, congrArg (fun z => z * mass p raw a) q.reference, ← sub_mul, ← mul_sub, abs_mul, abs_mul,
    abs_of_nonneg q.hK, abs_of_nonneg q.positive]
  exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left h q.hK).trans q.precision) q.positive

section Assembly
variable {X Y Z J C A : Type*} [Fintype Y] [DecidableEq Y]
    [Fintype J] [Fintype C] [Fintype A] [DecidableEq A]
    [MeasurableSpace Y] [MeasurableSingletonClass Y] [MeasurableSpace Z]
    {μ : Measure Z} {V : Submodule ℝ (Y → ℝ)} {π : X → Y} {f : X → J → ℝ}
    [Fintype D]

/-- The data prior to any estimate on a discrete projected kernel.
The elementary group alphabets may vary with both indices and the tuple. -/
structure Input (F : Type*) [Field F] [NumberField F] [DecidableEq (𝓞 F)]
    (d : KernelAssembly.Data V π f C A μ) (E D : Type*) [Fintype E] [Fintype D]
    [DecidableEq D] where
  pair : E → Y
  raw : E → ℝ
  sol : E → ℝ
  raw_eq : d.m = mass pair raw
  sol_eq : d.w = mass pair sol
  freeze : (J × C) → (J × C) → E → D
  pairs : (J × C) → (J × C) → D → A
  commute : ∀ i j x, d.p i j (pair x) = pairs i j (freeze i j x)
  fibres : ∀ i j a, Fibre F (freeze i j) a raw
    (fun x => sol x * (d.F (pair x) i.1 * d.F (pair x) j.1)) (d.R i j (pairs i j a)) d.e

variable {d : KernelAssembly.Data V π f C A μ}

def Input.pairing (q : Input F d E D) : d.Pairing E D where
  pair := q.pair
  raw := q.raw
  sol := q.sol
  raw_eq := q.raw_eq
  sol_eq := q.sol_eq
  freeze := q.freeze
  pairs := q.pairs
  commute := q.commute
  count i j a := (q.fibres i j a).estimate

def Input.comparison (q : Input F d E D) : MarginalCriterion.Comparison V π f C A μ :=
  d.assemble_paired q.pairing

theorem Input.restriction [IsFiniteMeasure μ] (q : Input F d E D) :
    RestrictionRank.Restriction V π f := d.restrict_paired q.pairing

end Assembly
end CountRestriction
#print axioms CountRestriction.Fibre.identity
#print axioms CountRestriction.Fibre.estimate
#print axioms CountRestriction.Input.pairing
#print axioms CountRestriction.Input.comparison
#print axioms CountRestriction.Input.restriction
