import MarginalCriterion
import PairTransfer
import CellTransport

/-!
# From unnormalised empirical errors to restriction

The elementary counts may use signed tests. The reference kernel is sampled
at a projected discrete point. A cell transport supplies the corrected masses
and a modulus bound for the reference kernel on the continuous product.
Every denominator below is local to the projection in question.
-/

noncomputable section
open MeasureTheory Finset MarginalControl PairTransfer

namespace KernelAssembly

variable {Y A : Type*} [Fintype Y] [DecidableEq A]

theorem mass_eq_sum (p : Y → A) (m : Y → ℝ) (a : A) :
    mass p m a = ∑ y ∈ univ.filter (fun y => p y = a), m y := by
  simp only [mass, Finset.sum_filter]

theorem mass_positive (p : Y → A) (m : Y → ℝ) (hm : ∀ y, 0 < m y) (y : Y) :
    0 < mass p m (p y) := by
  rw [mass_eq_sum]
  exact sum_pos (fun u _ => hm u) ⟨y,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩

/-- The quotient on an empty fibre is zero by real division in Lean.
In particular the marginal identity does not require surjectivity of p. -/
theorem quotient_identity (p : Y → A) (v m : Y → ℝ) (hm : ∀ y, 0 < m y) (a : A) :
    mass p v a = mass p v a / mass p m a * mass p m a := by
  by_cases h : ∃ y, p y = a
  · obtain ⟨y,rfl⟩ := h
    exact (div_mul_cancel₀ _ (mass_positive p m hm y).ne').symm
  · push Not at h
    simp [mass,h]

/-- Division costs no reciprocal of the smallest atom. B bounds only the
sampled reference kernel. The count then bounds the empirical quotient. -/
theorem quotient_error {v m m' K R ω e B ε : ℝ} (hm : 0 < m)
    (count : |v - R * m| ≤ e * m) (ratio : |m / m' - 1| ≤ ε)
    (bound : |R| ≤ B) (modulus : |K - R| ≤ ω) :
    |K - v / m'| ≤ ω + e + (B + e) * ε := by
  have he : |v / m - R| ≤ e := by
    rwa [div_sub' hm.ne', mul_comm m R, abs_div, abs_of_pos hm, div_le_iff₀ hm]
  have hb : |v / m| ≤ B + e := by
    calc
      _ = |R + (v / m - R)| := by rw [add_sub_cancel]
      _ ≤ _ := abs_add_le _ _
      _ ≤ _ := add_le_add bound he
  exact CellTransport.kernel_discrepancy hm ratio hb modulus (by rwa [abs_sub_comm])

variable {X Z J C : Type*} [Fintype J] [Fintype C] [Fintype A]
    [MeasurableSpace Y] [MeasurableSingletonClass Y] [MeasurableSpace Z]

/-- The input to assembly contains no normalized empirical kernel, no
marginal identity and no lower bound for the empirical quadratic form. -/
structure Data (V : Submodule ℝ (Y → ℝ)) (π : X → Y) (f : X → J → ℝ)
    (C A : Type*) [Fintype C] [Fintype A] [DecidableEq A] (μ : Measure Z) where
  T : Z → Y
  measurable : Measurable T
  masses : ∀ y, 0 < (μ.map T).real {y}
  m : Y → ℝ
  positive : ∀ y, 0 < m y
  w : Y → ℝ
  F : Y → J → ℝ
  support : ∀ y, w y ≠ 0 → ∃ x, π x = y ∧ F y = f x
  p : (J × C) → (J × C) → Y → A
  R : (J × C) → (J × C) → A → ℝ
  K : Z → (J × C) → (J × C) → ℝ
  c : ℝ
  B : ℝ
  e : ℝ
  ε : ℝ
  ω : ℝ
  hB : 0 ≤ B
  he : 0 ≤ e
  hε : 0 ≤ ε
  hω : 0 ≤ ω
  gap : Fintype.card (J × C) * (ω + e + (B + e) * ε) < c
  bounded : ∀ i j y, |R i j (p i j y)| ≤ B
  ratio : ∀ i j y,
    |mass (p i j) m (p i j y) /
      mass (p i j) (fun u => (μ.map T).real {u}) (p i j y) - 1| ≤ ε
  modulus : ∀ᵐ z ∂μ, ∀ i j, |K z i j - R i j (p i j (T z))| ≤ ω
  decompose : ∀ G : J → V, ∃ g : Y → (J × C) → ℝ,
    (∀ y j, ∑ k, g y (j,k) = (G j).val y) ∧
    (∀ i j, ∃ h : A → ℝ, ∀ y, g y i * g y j = h (p i j y)) ∧
    Integrable (fun z => quadratic (K z) (g (T z))) μ ∧
    c * (∫ z, sizeSq (g (T z)) ∂μ) ≤ ∫ z, quadratic (K z) (g (T z)) ∂μ

namespace Data

variable {μ : Measure Z} {V : Submodule ℝ (Y → ℝ)} {π : X → Y} {f : X → J → ℝ}
    (d : Data V π f C A μ)

def signed (i j : J × C) (y : Y) := d.w y * (d.F y i.1 * d.F y j.1)

def Count : Prop := ∀ i j a,
    |mass (d.p i j) (d.signed i j) a - d.R i j a * mass (d.p i j) d.m a| ≤
      d.e * mass (d.p i j) d.m a

def normalized (i j : J × C) (a : A) : ℝ :=
  mass (d.p i j) (d.signed i j) a /
    mass (d.p i j) (fun u => (μ.map d.T).real {u}) a

omit [MeasurableSingletonClass Y] in
/-- Only the point at which the estimate is evaluated needs positive mass. -/
theorem discrepancy (h : d.Count) : ∀ᵐ z ∂μ, ∀ i j,
    |d.K z i j - d.normalized i j (d.p i j (d.T z))| ≤ d.ω + d.e + (d.B + d.e) * d.ε := by
  filter_upwards [d.modulus] with z hz
  intro i j
  exact quotient_error (mass_positive (d.p i j) d.m d.positive (d.T z))
    (h i j _) (d.ratio i j _) (d.bounded i j _) (hz i j)

/-- Supply the comparison needed by the restriction and determinant theorems. -/
def assemble (h : d.Count) : MarginalCriterion.Comparison V π f C A μ where
  T := d.T
  measurable := d.measurable
  masses := d.masses
  w := d.w
  F := d.F
  support := d.support
  p := d.p
  H := d.normalized
  K := d.K
  marg := by
    intro i j a
    simpa only [mass_eq_sum, normalized, signed] using
      quotient_identity (d.p i j) (d.signed i j) (fun y => (μ.map d.T).real {y}) d.masses a
  c := d.c
  δ := d.ω + d.e + (d.B + d.e) * d.ε
  nonneg := add_nonneg (add_nonneg d.hω d.he) (mul_nonneg (add_nonneg d.hB d.he) d.hε)
  gap := d.gap
  discrepancy := d.discrepancy h
  decompose := d.decompose

theorem restrict [IsFiniteMeasure μ] (h : d.Count) : RestrictionRank.Restriction V π f :=
  MarginalCriterion.restrict (d.assemble h)

section Pairing

variable {U D : Type*} [Fintype U] [Fintype D] [DecidableEq D] [DecidableEq Y]

/-- U indexes the elementary product, D its frozen tuples. The two
pushforwards use the same pairing, but their weights need not coincide. -/
structure Pairing (d : Data V π f C A μ) (U D : Type*) [Fintype U] [Fintype D]
    [DecidableEq D] where
  pair : U → Y
  raw : U → ℝ
  sol : U → ℝ
  raw_eq : d.m = mass pair raw
  sol_eq : d.w = mass pair sol
  freeze : (J × C) → (J × C) → U → D
  pairs : (J × C) → (J × C) → D → A
  commute : ∀ i j u, d.p i j (pair u) = pairs i j (freeze i j u)
  count : ∀ i j a,
    |mass (freeze i j) (fun u => sol u * (d.F (pair u) i.1 * d.F (pair u) j.1)) a -
        d.R i j (pairs i j a) * mass (freeze i j) raw a| ≤
      d.e * mass (freeze i j) raw a

omit [MeasurableSingletonClass Y] in
/-- The elementary count, including empty solution fibres, is sufficient.
The paired marginal bound is derived by disintegration. -/
theorem paired_count (q : d.Pairing U D) : d.Count := by
  intro i j a
  let v := fun u => q.sol u * (d.F (q.pair u) i.1 * d.F (q.pair u) j.1)
  have h : d.signed i j = mass q.pair v := by
    funext y
    simp only [signed, q.sol_eq, mass, sum_mul]
    refine sum_congr rfl fun u _ => ?_
    by_cases hu : q.pair u = y <;> simp [hu,v]
  rw [h,q.raw_eq]
  exact PairTransfer.push_error q.pair (q.freeze i j) (q.pairs i j) (d.p i j)
    (q.commute i j) q.raw v (d.R i j) d.e (q.count i j) a

def assemble_paired (q : d.Pairing U D) : MarginalCriterion.Comparison V π f C A μ :=
  d.assemble (d.paired_count q)

theorem restrict_paired [IsFiniteMeasure μ] (q : d.Pairing U D) :
    RestrictionRank.Restriction V π f :=
  MarginalCriterion.restrict (d.assemble_paired q)

end Pairing

/-- For a specified orthogonal decomposition, the estimate also gives the
lower bound in the original (uncorrected) law. -/
theorem quantitative [IsFiniteMeasure μ] (h : d.Count)
    (full : ∀ y, |d.m y / (μ.map d.T).real {y} - 1| ≤ d.ε)
    (G : J → V) (g : Y → (J × C) → ℝ)
    (total : ∀ y j, ∑ k, g y (j,k) = (G j).val y)
    (fac : ∀ i j, ∃ r : A → ℝ, ∀ y, g y i * g y j = r (d.p i j y))
    (orth : (∑ y, (μ.map d.T).real {y} * ∑ j, ((G j).val y)^2) =
        ∑ y, (μ.map d.T).real {y} * sizeSq (g y))
    (hi : Integrable (fun z => quadratic (d.K z) (g (d.T z))) μ)
    (lower : d.c * (∫ z, sizeSq (g (d.T z)) ∂μ) ≤
        ∫ z, quadratic (d.K z) (g (d.T z)) ∂μ) :
    (d.c - Fintype.card (J × C) * (d.ω + d.e + (d.B + d.e) * d.ε)) / (1 + d.ε) *
        (∑ y, d.m y * ∑ j, ((G j).val y)^2) ≤
      ∑ y, d.w y * (∑ j, d.F y j * (G j).val y)^2 := by
  let F := fun y (i : J × C) => d.F y i.1
  have hl := MarginalControl.transfer (μ := μ) d.T d.measurable d.p d.w F g
    d.normalized d.K fac (d.assemble h).marg hi (d.assemble h).nonneg (d.discrepancy h) lower
  have ratio (y : Y) : d.m y ≤ (1 + d.ε) * (μ.map d.T).real {y} := by
    apply (div_le_iff₀ (d.masses y)).mp
    linarith only [(abs_le.mp (full y)).2]
  have eq (y : Y) : (∑ i, F y i * g y i) = ∑ j, d.F y j * (G j).val y := by
    rw [Fintype.sum_prod_type]
    simp only [F, ← Finset.mul_sum, total]
  simp_rw [eq] at hl
  exact MarginalControl.reweight d.m (fun y => (μ.map d.T).real {y})
    (fun y => ∑ j, ((G j).val y)^2) g d.hε (sub_pos.mpr d.gap).le
    (fun _ => sum_nonneg fun _ _ => sq_nonneg _) ratio orth hl

end Data

section Cylinders

omit [Fintype A] in
/-- A projected sum of singleton masses is the measure of the fibre. -/
theorem mass_fiber (p : Y → A) (ν : Measure Y) [IsFiniteMeasure ν] (a : A) :
    mass p (fun y => ν.real {y}) a = ν.real {y | p y = a} := by
  let s := univ.filter (fun y => p y = a)
  have hd : (s : Set Y).PairwiseDisjoint (fun y => ({y} : Set Y)) :=
    fun _ _ _ _ h => Set.disjoint_singleton.mpr h
  rw [mass_eq_sum, ← measureReal_biUnion_finset hd (fun _ _ => measurableSet_singleton _)]
  congr 1
  ext y
  simp [s]

variable {I : Type*} [Fintype I] [DecidableEq I] {α : I → Type*}
    [∀ i, Fintype (α i)]

/-- An encoding of the frozen tuple may have unused codes. Its nonempty
fibres should identify precisely the indicated coordinates. -/
def Freezes (p : (∀ i, α i) → A) (s : Finset I) : Prop :=
  ∀ u y, p u = p y ↔ ∀ i ∈ s, u i = y i

omit [Fintype A] in
theorem raw_cylinder (p : (∀ i, α i) → A) (s : Finset I) (hp : Freezes p s)
    (w : ∀ i, α i → ℝ) (norm : ∀ i, ∑ a, w i a = 1) (y : ∀ i, α i) :
    mass p (fun u => ∏ i, w i (u i)) (p y) = ∏ i ∈ s, w i (y i) := by
  classical
  let v := fun i (a : α i) => if i ∈ s → a = y i then w i a else 0
  calc
    _ = ∑ u : ∀ i, α i, ∏ i, v i (u i) := by
      unfold mass
      refine sum_congr rfl fun u _ => ?_
      by_cases h : p u = p y
      · rw [if_pos h]
        exact prod_congr rfl fun i _ => (if_pos ((hp u y).mp h i)).symm
      · rw [if_neg h]
        have hn := mt (hp u y).mpr h
        push Not at hn
        obtain ⟨i,hi,hne⟩ := hn
        exact (prod_eq_zero (mem_univ i) (by simp [v,hi,hne])).symm
    _ = ∏ i, ∑ a, v i a := by rw [Fintype.prod_sum]
    _ = ∏ i, if i ∈ s then w i (y i) else 1 := by
      refine prod_congr rfl fun i _ => ?_
      by_cases h : i ∈ s <;> simp [v,h,norm]
    _ = _ := by rw [← Finset.prod_filter]; simp

variable [MeasurableSpace (∀ i, α i)] [MeasurableSingletonClass (∀ i, α i)]

omit [Fintype A] in
theorem pushed_cylinder (p : (∀ i, α i) → A) (s : Finset I) (hp : Freezes p s)
    (ν : Measure (∀ i, α i)) [IsFiniteMeasure ν] (y : ∀ i, α i) :
    mass p (fun u => ν.real {u}) (p y) = ν.real (CellTransport.cylinder s y) := by
  rw [mass_fiber]
  congr 1
  ext u
  rw [Set.mem_setOf_eq,hp u y,CellTransport.cylinder,Set.mem_pi]
  constructor
  · intro h i _
    by_cases hi : i ∈ s
    · simpa only [if_pos hi,Set.mem_singleton_iff] using h i hi
    · simp [hi]
  · intro h i hi
    simpa only [if_pos hi,Set.mem_singleton_iff] using h i (Set.mem_univ i)

omit [Fintype A] in
/-- Pass directly from the output of CellTransport.eventually_transport
to the projected mass-ratio hypothesis of Data. -/
theorem cylinder_ratio (w : ∀ i, α i → ℝ) (norm : ∀ i, ∑ a, w i a = 1)
    (ν : Measure (∀ i, α i)) [IsFiniteMeasure ν] {ε : ℝ}
    (hr : ∀ s (y : ∀ i, α i), |(∏ i ∈ s, w i (y i)) / ν.real (CellTransport.cylinder s y) - 1| ≤ ε)
    (p : (∀ i, α i) → A) (s : Finset I) (hp : Freezes p s) (y : ∀ i, α i) :
    |mass p (fun u => ∏ i, w i (u i)) (p y) /
      mass p (fun u => ν.real {u}) (p y) - 1| ≤ ε := by
  rw [raw_cylinder p s hp w norm y, pushed_cylinder p s hp ν y]
  exact hr s y

omit [∀ i, Fintype (α i)] [MeasurableSingletonClass (∀ i, α i)] in
/-- The same hypothesis gives the full-atom comparison in quantitative. -/
theorem full_ratio (w : ∀ i, α i → ℝ) (ν : Measure (∀ i, α i)) {ε : ℝ}
    (hr : ∀ s (y : ∀ i, α i), |(∏ i ∈ s, w i (y i)) / ν.real (CellTransport.cylinder s y) - 1| ≤ ε)
    (y : ∀ i, α i) : |(∏ i, w i (y i)) / ν.real {y} - 1| ≤ ε := by
  simpa [CellTransport.cylinder,Set.univ_pi_singleton] using hr univ y

end Cylinders

section Supplement

/-- Normalization for the per-coordinate raw weights of
CellTransport.eventually_transport, without summing over the product. -/
theorem support_sum {U D : Type*} [MeasurableSpace U] [MeasurableSingletonClass U]
    [Fintype D] (ν : Measure U) [IsProbabilityMeasure ν] (d : D → U)
    (inj : Function.Injective d) (supp : ∀ᵐ u ∂ν, u ∈ Set.range d) :
    ∑ a, ν.real {d a} = 1 := by
  simpa [CellTransport.cellMass] using
    CellTransport.cellMass_eq ν (fun _ => ()) d inj supp ()

/-- A sampled reference kernel that factors through each projected tuple
has the required pullback bound by the coordinatewise displacement alone. -/
theorem sampled_modulus {I L U : Type*} {β E : I → Type*} [∀ i, PseudoMetricSpace (E i)]
    [MeasurableSpace (∀ i, E i)] (μ : Measure (∀ i, E i))
    (d : ∀ i, β i → E i) (T : ∀ i, E i → β i)
    (p : L → L → (∀ i, β i) → U) (R : L → L → U → ℝ) (K : (∀ i, E i) → L → L → ℝ)
    {ρ ω : ℝ} (disp : ∀ i z, dist (d i (T i z)) z ≤ ρ)
    (sample : ∀ i j y, R i j (p i j y) = K (fun k => d k (y k)) i j)
    (modulus : ∀ x y, (∀ k, dist (x k) (y k) ≤ ρ) → ∀ i j, |K x i j - K y i j| ≤ ω) :
    ∀ᵐ z ∂μ, ∀ i j, |K z i j - R i j (p i j (CellTransport.joint T z))| ≤ ω := by
  refine Filter.Eventually.of_forall fun z i j => ?_
  rw [sample]
  exact modulus _ _ (fun k => by rw [dist_comm]; exact disp k (z k)) i j

end Supplement

end KernelAssembly

#print axioms KernelAssembly.Data.assemble
#print axioms KernelAssembly.Data.restrict
#print axioms KernelAssembly.Data.assemble_paired
#print axioms KernelAssembly.Data.restrict_paired
#print axioms KernelAssembly.Data.quantitative
#print axioms KernelAssembly.cylinder_ratio
#print axioms KernelAssembly.full_ratio
#print axioms KernelAssembly.support_sum
#print axioms KernelAssembly.sampled_modulus
