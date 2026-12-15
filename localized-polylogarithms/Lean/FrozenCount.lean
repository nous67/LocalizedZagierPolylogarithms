import BernsteinCount
import ArcAssembly
import LocalEuler
import FourierTail

/-!
# A quantitative criterion for the uniform frozen count

The alphabets U,V,W may be all free tuples in their groups. No lower
bound on any atom is used. The analytic input consists of a packet
cover and local estimates for finitely many polynomial product tests.
-/
noncomputable section
open MeasureTheory Finset NumberField IsDedekindDomain
open WeightFive.FourierCount ArcAssembly BernsteinCount
open scoped unitInterval
namespace FrozenCount

variable {F : Type*} [Field F] [NumberField F]
    {U V W Z : Type*} [Fintype U] [Fintype V] [Fintype W]
    [TopologicalSpace Z]

/-- A, B and C include all fixed factors, with signs set by the order
of the three groups. The functions a,b,c include the free masses. -/
structure Equation (F U V W Z : Type*) [Field F] [NumberField F] where
  A : 𝓞 F
  B : 𝓞 F
  C : 𝓞 F
  u : U → 𝓞 F
  v : V → 𝓞 F
  w : W → 𝓞 F
  a : U → ℝ
  b : V → ℝ
  c : W → ℝ
  ha : ∀ i, 0 ≤ a i
  hb : ∀ j, 0 ≤ b j
  hc : ∀ l, 0 ≤ c l
  point : U → V → W → Z
  scale : ℝ
  hs : 0 ≤ scale

variable (e : Equation F U V W Z) [DecidableEq (𝓞 F)]

def Equation.count : C(Z,ℝ) →ₗ[ℝ] ℝ where
  toFun f := e.scale * ∑ i, ∑ j, ∑ l,
    if e.A*e.u i + e.B*e.v j = e.C*e.w l then
      e.a i * e.b j * e.c l * f (e.point i j l) else 0
  map_add' f g := by
    simp only [ContinuousMap.add_apply, mul_add, ite_add_zero, sum_add_distrib]
  map_smul' r f := by
    simp only [ContinuousMap.smul_apply, RingHom.id_apply, smul_eq_mul]
    rw [mul_left_comm r]
    congr 1
    rw [mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun l _ => ?_
    split_ifs <;> ring

theorem count_positive : Positive e.count := by
  intro f hf
  apply mul_nonneg e.hs
  refine sum_nonneg fun i _ => sum_nonneg fun j _ => sum_nonneg fun l _ => ?_
  split_ifs
  · exact mul_nonneg (mul_nonneg (mul_nonneg (e.ha i) (e.hb j)) (e.hc l)) (hf _)
  · exact le_rfl

def singular (F : Type*) [Field F] [NumberField F] (bad : Finset (HeightOneSpectrum (𝓞 F))) :=
  ∏' p, (1 + SingularProduct.correction (SingularProduct.primeNorm F) bad p)

open scoped FourierTransform
open FourierTail

/-- The density includes the reciprocal dual covolume. Its construction
and the decay estimate are external. Inversion is proved here. -/
structure ArchInput (main trunc : ℂ) where
  ι : Type
  κ : Type
  [fi : Fintype ι]
  [fk : Fintype κ]
  [ne : Nonempty (ι ⊕ κ ⊕ κ)]
  density : Coordinates ι κ → ℂ
  integrable : Integrable density
  continuous : ContinuousAt density 0
  L : ℝ
  b : ℝ
  A : ℝ
  C : ℝ
  k : ℝ
  pos : 0 < L
  order : (Module.finrank ℝ (Coordinates ι κ) : ℝ) < k
  decay : ∀ w, L ^ b < ‖w‖ → ‖𝓕 density w‖ ≤ C * L ^ A * ‖w‖ ^ (-k)
  value : main = density 0
  window : trunc = ((4:ℝ) ^ Fintype.card κ) •
      (∫ w in archBox ι κ (L^b), 𝓕 density (traceMap ι κ w))

attribute [local instance] ArchInput.fi ArchInput.fk ArchInput.ne

def ArchInput.cost {m t : ℂ} (z : ArchInput m t) :=
  z.C * FourierTail.factor (Coordinates z.ι z.κ) z.k *
    z.L ^ (z.A - z.b * (z.k - Module.finrank ℝ (Coordinates z.ι z.κ)))

omit [DecidableEq (𝓞 F)] in
theorem ArchInput.error {m t : ℂ} (z : ArchInput m t) :
    ‖t - m‖ ≤ z.cost := by
  have h := FourierTail.trace_box z.integrable z.continuous z.pos z.order z.decay
  rw [← z.value, ← z.window] at h
  rw [norm_sub_rev]
  exact h

section Local
variable {Ω β P Q : Type*} [MeasurableSpace Ω] [MeasurableSpace β]
  [Fintype P] [Fintype Q] {μ : Measure Ω} {ν : Measure β}
  {f g h : Ω → ℂ}

/-- Six separate local budgets. The peak height and the local and global
energy bounds are in the packet data. The last bound charges only the
conductor ideals and the displacement volume, not the number of centers. -/
structure Budgets (F : Type*) [Field F] [NumberField F]
    (d : Split μ f g h P Q ν) (target ε : ℝ) where
  a : 𝓞 F
  b : 𝓞 F
  c : 𝓞 F
  nz : a*b*c ≠ 0
  ab : IsCoprime a b
  ac : IsCoprime a c
  bc : IsCoprime b c
  two : ∀ p, SingularProduct.primeNorm F p = 2 → a*b*c ∈ p.asIdeal
  cutoff : ℝ
  pos : 0 < cutoff
  ideals : Finset (Ideal (𝓞 F))
  includes : ∀ J₀ ∉ ideals, cutoff ≤ (Ideal.absNorm J₀ : ℝ)
  factor : d.series = (singular F (LocalEuler.exceptional F nz) : ℂ)
  partialSum : d.s₀ = ∑ J₀ ∈ ideals, LocalEuler.idealTerm F J₀ a b c
  arch : ArchInput d.density d.a₀
  matchTarget : d.series * d.density = (target : ℂ)
  approximation : d.err ≤ ε/6
  series : (∑' J₀, ‖LocalEuler.idealTerm F J₀ a b c‖ * Real.sqrt (Ideal.absNorm J₀)) /
    Real.sqrt cutoff * ‖d.a₀‖ ≤ ε/6
  inversion : ‖d.series‖ * arch.cost ≤ ε/6
  minor : d.u * (Real.sqrt (∫ t, ‖g t‖^2 ∂μ) * Real.sqrt (∫ t, ‖h t‖^2 ∂μ)) ≤ ε/6
  large : ∑ p, (d.large p).cost ≤ ε/6
  exceptional : ∑ q, ν.real Set.univ * (d.exceptional q).ε ≤ ε/6

omit [DecidableEq (𝓞 F)] in
theorem Budgets.bound {d : Split μ f g h P Q ν} {target ε : ℝ}
    (a : Budgets F d target ε) : d.cost ≤ ε := by
  have hz : ‖d.s₀ - d.series‖ * ‖d.a₀‖ ≤ ε/6 := by
    apply le_trans _ a.series
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    rw [a.partialSum, a.factor, norm_sub_rev]
    exact LocalEuler.ideal_error F a.nz a.ab a.ac a.bc a.two a.ideals a.pos a.includes
  have hi := (mul_le_mul_of_nonneg_left a.arch.error (norm_nonneg d.series)).trans a.inversion
  unfold Split.cost
  linarith only [a.approximation, hz, hi, a.minor, a.large, a.exceptional]

end Local

variable {P Q β : Type*} [Fintype P] [Fintype Q] [MeasurableSpace β]
  (ν : Measure β) [IsFiniteMeasure ν]

omit [DecidableEq (𝓞 F)] in
def Equation.packets (e : Equation F U V W Z) (a : U → ℝ) (b : V → ℝ) (c : W → ℝ)
    (P Q : Type*) {β : Type*} [MeasurableSpace β] (ν : Measure β) :=
  Split (ENNReal.ofReal e.scale • prob (Axis F))
    (poly (coords F) (fun i => e.A * e.u i) (fun i => (e.a i : ℂ) * a i))
    (poly (coords F) (fun j => e.B * e.v j) (fun j => (e.b j : ℂ) * b j))
    (poly (coords F) (fun l => -e.C * e.w l) (fun l => (e.c l : ℂ) * c l)) P Q ν

/-- One product estimate obtained from its local data. -/
theorem product (φ : C(Z,ℝ)) (a : U → ℝ) (b : V → ℝ) (c : W → ℝ)
    (fac : ∀ i j l, φ (e.point i j l) = a i*b j*c l)
    (d : e.packets a b c P Q ν) {r ε : ℝ} (t : Budgets F d r ε) :
    |e.count φ - r| ≤ ε := by
  have est := ArcAssembly.frozen_bound F e.A e.B e.C e.u e.v e.w
    (fun i => (e.a i : ℂ)*a i) (fun j => (e.b j : ℂ)*b j) (fun l => (e.c l : ℂ)*c l)
    e.hs d
  rw [t.matchTarget] at est
  have he : (e.count φ : ℂ) = (e.scale : ℂ) * ∑ i, ∑ j, ∑ l,
      if e.A * e.u i + e.B * e.v j = e.C * e.w l then
        ((e.a i:ℂ) * a i) * ((e.b j:ℂ) * b j) * ((e.c l:ℂ) * c l) else 0 := by
    simp only [Equation.count, LinearMap.coe_mk, AddHom.coe_mk, fac,
      Complex.ofReal_mul,Complex.ofReal_sum]
    congr 1
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun l _ => ?_
    split_ifs <;> push_cast <;> ring
  have hr : ‖((e.count φ:ℝ):ℂ) - (r:ℂ)‖ ≤ ε := by
    rw [he]
    exact est.trans t.bound
  rwa [← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs] at hr


variable {D : Type*} [Fintype D] [DecidableEq D] [CompactSpace Z] [Nonempty Z]

/- Separation holds whenever each displayed coordinate belongs to a single group.
A coordinate of a fixed factor is allowed to be constant. -/
omit [Fintype U] [Fintype V] [Fintype W] [DecidableEq (𝓞 F)] [CompactSpace Z] [Nonempty Z] [DecidableEq D] in
theorem factorize (p : D → C(Z,I))
    (group : ∀ d, (∃ s : U → I, ∀ i j l, p d (e.point i j l) = s i) ∨
                  (∃ s : V → I, ∀ i j l, p d (e.point i j l) = s j) ∨
                  (∃ s : W → I, ∀ i j l, p d (e.point i j l) = s l))
    (n : ℕ) (k : Grid D n) :
    ∃ (a : U → ℝ) (b : V → ℝ) (c : W → ℝ), ∀ i j l,
      atom p n k (e.point i j l) = a i*b j*c l := by
  have h : ∀ d, ∃ (a : U → ℝ) (b : V → ℝ) (c : W → ℝ), ∀ i j l,
      bernstein n (k d) (p d (e.point i j l)) = a i*b j*c l := by
    intro d
    rcases group d with ⟨s,hs⟩ | ⟨s,hs⟩ | ⟨s,hs⟩
    · exact ⟨fun i => bernstein n (k d) (s i), fun _ => 1, fun _ => 1, by simp [hs]⟩
    · exact ⟨fun _ => 1, fun j => bernstein n (k d) (s j), fun _ => 1, by simp [hs]⟩
    · exact ⟨fun _ => 1, fun _ => 1, fun l => bernstein n (k d) (s l), by simp [hs]⟩
  choose a b c hc using h
  refine ⟨fun i => ∏ d, a d i, fun j => ∏ d, b d j, fun l => ∏ d, c d l, ?_⟩
  intro i j l
  change (∏ d, bernstein n (k d) (p d (e.point i j l))) = _
  simp only [hc, Finset.prod_mul_distrib]

/-- Local estimates for one finite grid suffice for *all* continuous tests
with the indicated size and coordinate Lipschitz bounds. -/
theorem uniform (p : D → C(Z,I)) {n : ℕ} (hn : n ≠ 0)
    (R : C(Z,ℝ) →ₗ[ℝ] ℝ) (hR : Positive R) {T B : ℝ} (ht : 1 ≤ T)
    (hnT : Fintype.card D * T^2 ≤ (n:ℝ)) (hb : R 1 ≤ B)
    (data : ∀ k : Grid D n, ∃ (a : U → ℝ) (b : V → ℝ) (c : W → ℝ),
      (∀ i j l, atom p n k (e.point i j l) = a i*b j*c l) ∧
      ∃ d : e.packets a b c P Q ν,
        Nonempty (Budgets F d (R (atom p n k)) (1/(T*((n:ℝ)+1)^Fintype.card D))))
    (f : C(Z,ℝ)) (hf : ∀ z, |f z| ≤ 1)
    (lip : ∀ z y, (f z - f y)^2 ≤ ∑ i, ((p i z : ℝ) - (p i y : ℝ))^2) :
    |e.count f - R f| ≤ (2*B+2)/T := by
  refine BernsteinCount.precision p hn _ _ (count_positive e) hR ht hnT hb ?_ f hf lip
  intro k
  obtain ⟨a,b,c,fac,d,⟨budget⟩⟩ := data k
  exact product e ν _ a b c fac d budget

end FrozenCount
#print axioms FrozenCount.ArchInput.error
#print axioms FrozenCount.count_positive
#print axioms FrozenCount.Budgets.bound
#print axioms FrozenCount.product
#print axioms FrozenCount.factorize
#print axioms FrozenCount.uniform
