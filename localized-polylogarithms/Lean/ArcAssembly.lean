import FourierCount
import OverlapControl
import ExactCenters

/-!
# A finite error bound for a frozen number-field equation

The measure μ includes the scaling of the count. The main set is evaluated
by a truncated local model. Its complement only has to be covered. Large
packets may overlap, and the exceptional centers may depend on displacement.
The cost of the latter involves volume and normalized energies, with no
cardinality factor for the center fibers.
-/
noncomputable section
open MeasureTheory Finset NumberField
open WeightFive.FourierCount
namespace ArcAssembly

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {f g h : Ω → ℂ}

def prod3 (f g h : Ω → ℂ) (t : Ω) := f t * g t * h t

/-- One dyadic range. Gcd norms are D,E, and T = H^(d/5). -/
structure Packet (μ : Measure Ω) (f g h : Ω → ℂ) where
  region : Set Ω
  measurable : MeasurableSet region
  a : ℕ
  b : ℕ
  c : ℕ
  r : ℕ
  T : ℝ
  C : ℝ
  x : ℝ
  Z : ℝ
  D : ℝ
  E : ℝ
  A : ℝ
  B : ℝ
  hT : 1 ≤ T
  hC : 0 ≤ C
  hx : 0 ≤ x
  hZ : 0 < Z
  hD : 1 ≤ D
  hE : 1 ≤ E
  hA : 0 ≤ A
  hB : 0 < B
  height : x ≤ C * T ^ (5*(a+b+c)+1)
  budget : 2*(a+b+c)-a+2 ≤ r
  sup : ∀ᵐ t ∂μ.restrict region, ‖f t‖^2 ≤ A / (D*E*Z)
  left : (∫ t in region, ‖g t‖^2 ∂μ) ≤ B*D*(1 + OverlapControl.overlap T x Z D r b)
  right : (∫ t in region, ‖h t‖^2 ∂μ) ≤ B*E*(1 + OverlapControl.overlap T x Z E r c)
  globalRight : (∫ t in region, ‖h t‖^2 ∂μ) ≤ B*T^(5*c)

def Packet.cost (p : Packet μ f g h) :=
  Real.sqrt (p.A * p.B ^ 2 * (1 / p.Z + 2 * p.C / p.T ^ 9))

theorem Packet.charge (p : Packet μ f g h) (hg : MemLp g 2 μ) (hh : MemLp h 2 μ) :
    (∫ t in p.region, ‖prod3 f g h t‖ ∂μ) ≤ p.cost := by
  exact Real.le_sqrt_of_sq_le (OverlapControl.absolute_arc (g := p.a) (h := p.b)
    (k := p.c) (r := p.r) p.hT p.hC p.hZ p.hx p.hD p.hE p.height p.budget p.hA p.hB
    (hg.restrict _) (hh.restrict _) p.sup p.left p.right p.globalRight)

/-- Pointwise model at one prescribed conductor and displacement. Finite
sets can be reindexed at each displacement. The type carries data only
for that one displacement, requiring no measurable choice of reindexing. -/
structure Center where
  n : ℕ
  m : ℕ
  l : ℕ
  D : ℕ
  E : ℕ
  p : Fin n → Fin m
  q : Fin n → Fin l
  u : Fin n → ℂ
  v : Fin m → ℂ
  w : Fin l → ℂ
  A : ℝ
  B : ℝ
  C : ℝ
  hd : 0 < D
  he : 0 < E
  ha : 0 ≤ A
  hp : ∀ y, (univ.filter fun x => p x = y).card ≤ D
  hq : ∀ z, (univ.filter fun x => q x = z).card ≤ E
  hu : ∀ x, ‖u x‖^2 ≤ A / (D * (E:ℝ))
  hv : ∑ y, ‖v y‖^2 ≤ B
  hw : ∑ z, ‖w z‖^2 ≤ C

def Center.mass (p : Center) := ∑ x, ‖p.u x * p.v (p.p x) * p.w (p.q x)‖

theorem Center.bound (p : Center) : p.mass ^ 2 ≤ p.A * p.B * p.C :=
  ExactCenters.cancellation p.p p.q p.u p.v p.w p.hd p.he p.hp p.hq p.ha p.hu p.hv p.hw

variable {β : Type*} [MeasurableSpace β]

/-- One exceptional conductor. Uniform energy product at most ε². -/
structure Exceptional (μ : Measure Ω) (f g h : Ω → ℂ) (ν : Measure β) where
  region : Set Ω
  measurable : MeasurableSet region
  load : β → ℝ
  ε : ℝ
  nonneg : 0 ≤ ε
  mapBound : (∫ t in region, ‖prod3 f g h t‖ ∂μ) ≤ ∫ z, load z ∂ν
  centers : ∀ᵐ z ∂ν, ∃ p : Center, load z ≤ p.mass ∧ p.A * p.B * p.C ≤ ε^2

variable {ν : Measure β} [IsFiniteMeasure ν]

theorem Exceptional.charge (p : Exceptional μ f g h ν) :
    (∫ t in p.region, ‖prod3 f g h t‖ ∂μ) ≤ ν.real Set.univ * p.ε := by
  refine p.mapBound.trans ?_
  have hl : ∀ᵐ z ∂ν, p.load z ≤ p.ε := by
    filter_upwards [p.centers] with z hz
    obtain ⟨a,ha,hb⟩ := hz
    exact ha.trans (le_of_sq_le_sq (a.bound.trans hb) p.nonneg)
  by_cases hi : Integrable p.load ν
  · simpa only [integral_const, smul_eq_mul] using integral_mono_ae hi (integrable_const p.ε) hl
  · rw [integral_undef hi]
    exact mul_nonneg measureReal_nonneg p.nonneg

theorem small_integral (hg : MemLp g 2 μ) (hh : MemLp h 2 μ)
    {s : Set Ω} {u : ℝ} (hu : 0 ≤ u) (hf : ∀ᵐ t ∂μ.restrict s, ‖f t‖ ≤ u) :
    (∫ t in s, ‖prod3 f g h t‖ ∂μ) ≤
      u * (Real.sqrt (∫ t, ‖g t‖^2 ∂μ) * Real.sqrt (∫ t, ‖h t‖^2 ∂μ)) := by
  have h₂ : MemLp g (ENNReal.ofReal 2) μ := by simpa using hg
  have h₃ : MemLp h (ENNReal.ofReal 2) μ := by simpa using hh
  have cs : (∫ t, ‖g t‖ * ‖h t‖ ∂μ) ≤
      Real.sqrt (∫ t, ‖g t‖^2 ∂μ) * Real.sqrt (∫ t, ‖h t‖^2 ∂μ) := by
    simpa only [Real.rpow_two, Real.sqrt_eq_rpow] using
      integral_mul_norm_le_Lp_mul_Lq Real.HolderConjugate.two_two h₂ h₃
  have hi := hg.norm.integrable_mul hh.norm
  calc
    _ ≤ ∫ t in s, u * (‖g t‖ * ‖h t‖) ∂μ := by
      apply integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => norm_nonneg _)
        (hi.const_mul _).integrableOn
      filter_upwards [hf] with t ht
      rw [prod3,norm_mul,norm_mul,mul_assoc]
      exact mul_le_mul_of_nonneg_right ht (by positivity)
    _ ≤ ∫ t, u * (‖g t‖ * ‖h t‖) ∂μ :=
      setIntegral_le_integral (hi.const_mul _) (Filter.Eventually.of_forall fun _ => by positivity)
    _ ≤ _ := by rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left cs hu


omit [IsFiniteMeasure ν] in
theorem cover_sum {ι : Type*} [Fintype ι] {F : Ω → ℂ}
    (hi : Integrable F μ) {M : Set Ω} (hm : MeasurableSet M)
    (S : ι → Set Ω) (hs : ∀ i, MeasurableSet (S i))
    (hc : ∀ᵐ t ∂μ, t ∈ M ∨ ∃ i, t ∈ S i)
    (b : ι → ℝ) (hb : ∀ i, (∫ t in S i, ‖F t‖ ∂μ) ≤ b i) :
    ‖∫ t in Mᶜ, F t ∂μ‖ ≤ ∑ i, b i := by
  let G := fun t => ‖F t‖
  let W := fun i => (S i).indicator G
  have hW : ∀ i, Integrable (W i) μ := fun i => hi.norm.indicator (hs i)
  have hp : ∀ i t, 0 ≤ W i t := fun i t => Set.indicator_nonneg (fun _ _ => norm_nonneg _) _
  have hpt : ∀ᵐ t ∂μ, Mᶜ.indicator G t ≤ ∑ i, W i t := by
    filter_upwards [hc] with t ht
    rcases ht with ht | ⟨i,hit⟩
    · rw [Set.indicator_of_notMem (Set.notMem_compl_iff.mpr ht)]
      exact sum_nonneg (fun i _ => hp i t)
    · apply le_trans _ (single_le_sum (f := fun j => W j t) (fun j _ => hp j t) (mem_univ i))
      change Mᶜ.indicator G t ≤ (S i).indicator G t
      rw [Set.indicator_of_mem hit]
      by_cases he : t ∈ Mᶜ
      · rw [Set.indicator_of_mem he]
      · rw [Set.indicator_of_notMem he]
        exact norm_nonneg _
  refine (norm_integral_le_integral_norm _).trans ?_
  change (∫ t in Mᶜ, G t ∂μ) ≤ _
  rw [← integral_indicator hm.compl]
  apply le_trans (integral_mono_ae (hi.norm.indicator hm.compl)
    (integrable_finset_sum univ (fun i _ => hW i)) hpt)
  rw [integral_finset_sum _ (fun i _ => hW i)]
  refine sum_le_sum fun i _ => ?_
  unfold W
  rw [integral_indicator (hs i)]
  exact hb i

variable {P Q : Type*} [Fintype P] [Fintype Q]

/-- Estimates to be supplied for a single product test. The main term is
a product of a series and an integral. One can put the covolume factor
in either one. The truncation errors need not have a prescribed rate. -/
structure Split (μ : Measure Ω) (f g h : Ω → ℂ) (P Q : Type*) (ν : Measure β) where
  main : Set Ω
  hmain : MeasurableSet main
  small : Set Ω
  hsmall : MeasurableSet small
  u : ℝ
  hu : 0 ≤ u
  threshold : ∀ᵐ t ∂μ.restrict small, ‖f t‖ ≤ u
  large : P → Packet μ f g h
  exceptional : Q → Exceptional μ f g h ν
  cover : ∀ᵐ t ∂μ, t ∈ main ∨ t ∈ small ∨
    (∃ p, t ∈ (large p).region) ∨ ∃ q, t ∈ (exceptional q).region
  series : ℂ
  density : ℂ
  s₀ : ℂ
  a₀ : ℂ
  err : ℝ
  approximation : ‖(∫ t in main, prod3 f g h t ∂μ) - s₀ * a₀‖ ≤ err

noncomputable def Split.cost (d : Split μ f g h P Q ν) :=
  d.err + ‖d.s₀ - d.series‖ * ‖d.a₀‖ + ‖d.series‖ * ‖d.a₀ - d.density‖ +
    (d.u * (Real.sqrt (∫ t, ‖g t‖^2 ∂μ) * Real.sqrt (∫ t, ‖h t‖^2 ∂μ)) +
      ((∑ p, (d.large p).cost) + ∑ q, ν.real Set.univ * (d.exceptional q).ε))

theorem estimate (d : Split μ f g h P Q ν)
    (hi : Integrable (prod3 f g h) μ) (hg : MemLp g 2 μ) (hh : MemLp h 2 μ) :
    ‖(∫ t, prod3 f g h t ∂μ) - d.series * d.density‖ ≤ d.cost := by
  let S : Option (P ⊕ Q) → Set Ω
    | none => d.small
    | some (.inl p) => (d.large p).region
    | some (.inr q) => (d.exceptional q).region
  let b : Option (P ⊕ Q) → ℝ
    | none => d.u * (Real.sqrt (∫ t, ‖g t‖^2 ∂μ) * Real.sqrt (∫ t, ‖h t‖^2 ∂μ))
    | some (.inl p) => (d.large p).cost
    | some (.inr q) => ν.real Set.univ * (d.exceptional q).ε
  have hr : ‖∫ t in d.mainᶜ, prod3 f g h t ∂μ‖ ≤ ∑ i, b i := by
    refine cover_sum hi d.hmain S ?_ ?_ b ?_
    · rintro (_|p|q)
      · exact d.hsmall
      · exact (d.large p).measurable
      · exact (d.exceptional q).measurable
    · filter_upwards [d.cover] with t ht
      rcases ht with ht|ht|⟨p,hp⟩|⟨q,hq⟩
      · exact Or.inl ht
      · exact Or.inr ⟨none,ht⟩
      · exact Or.inr ⟨some (.inl p),hp⟩
      · exact Or.inr ⟨some (.inr q),hq⟩
    · rintro (_|p|q)
      · exact small_integral hg hh d.hu d.threshold
      · exact (d.large p).charge hg hh
      · exact (d.exceptional q).charge
  have hm : ‖(∫ t in d.main, prod3 f g h t ∂μ) - d.series * d.density‖ ≤
      d.err + ‖d.s₀ - d.series‖ * ‖d.a₀‖ + ‖d.series‖ * ‖d.a₀ - d.density‖ := by
    rw [show (∫ t in d.main, prod3 f g h t ∂μ) - d.series * d.density =
       ((∫ t in d.main, prod3 f g h t ∂μ) - d.s₀*d.a₀ + (d.s₀-d.series)*d.a₀)
          + d.series*(d.a₀-d.density) by ring]
    rw [← norm_mul, ← norm_mul]
    exact (norm_add_le _ _).trans
      (add_le_add ( (norm_add_le _ _).trans (add_le_add d.approximation le_rfl)) le_rfl)
  rw [← integral_add_compl d.hmain hi, add_sub_right_comm]
  refine (norm_add_le _ _).trans (add_le_add hm ?_)
  simpa only [Fintype.sum_option, Fintype.sum_sum_type, b] using hr


/-- For the count the scale λ is Y^d. The finite alphabets index all
unfrozen tuples in their group. The constants A,B,C absorb frozen values.
No injectivity of the product maps is needed. The displayed orientation is
the order g,h,k with the signs absorbed by the coefficients. -/
theorem frozen_bound (F : Type*) [Field F] [NumberField F] [DecidableEq (𝓞 F)]
    {I J K : Type*} [Fintype I] [Fintype J] [Fintype K]
    (A B C : 𝓞 F) (u : I → 𝓞 F) (v : J → 𝓞 F) (w : K → 𝓞 F)
    (a : I → ℂ) (b : J → ℂ) (c : K → ℂ) {scale : ℝ} (hs : 0 ≤ scale)
    (d : Split (ENNReal.ofReal scale • prob (Axis F))
      (poly (coords F) (fun i => A * u i) a)
      (poly (coords F) (fun j => B * v j) b)
      (poly (coords F) (fun k => -C * w k) c) P Q ν) :
    ‖(scale : ℂ) * (∑ i, ∑ j, ∑ k, if A*u i + B*v j = C*w k then a i*b j*c k else 0)
      - d.series * d.density‖ ≤ d.cost := by
  let m := ENNReal.ofReal scale • prob (Axis F)
  let f := poly (coords F) (fun i => A * u i) a
  let g := poly (coords F) (fun j => B * v j) b
  let h := poly (coords F) (fun k => -C * w k) c
  have hf : Continuous f := continuous_poly _ _ _
  have hg : Continuous g := continuous_poly _ _ _
  have hh : Continuous h := continuous_poly _ _ _
  haveI : IsFiniteMeasure m := by
    constructor
    simp only [m, Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
    exact ENNReal.ofReal_lt_top
  have hI : Integrable (prod3 f g h) m :=
    ((hf.mul hg).mul hh).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hg' : MemLp g 2 m := hg.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hh' : MemLp h 2 m := hh.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have eq : (∫ t, prod3 f g h t ∂m) =
      (scale : ℂ) * (∑ i, ∑ j, ∑ k, if A*u i + B*v j = C*w k then a i*b j*c k else 0) := by
    unfold m prod3 f g h
    rw [integral_smul_measure, ENNReal.toReal_ofReal hs, frozen]
    exact Complex.real_smul
  rw [← eq]
  exact estimate d hI hg' hh'

end ArcAssembly
#print axioms ArcAssembly.Packet.charge
#print axioms ArcAssembly.Exceptional.charge
#print axioms ArcAssembly.cover_sum
#print axioms ArcAssembly.estimate
#print axioms ArcAssembly.frozen_bound
