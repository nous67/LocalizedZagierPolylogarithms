import OverlapControl
import TileScales

/-!
# Summing the far dyadic packets after the global Parseval cap

The measure in each packet incorporates the restriction to the assigned
set and the common dilation factor. The local estimates are (B) in the
two groups treated by Cauchy–Schwarz. Only the last group needs the
global Parseval cap. We retain fixed constants in the pointwise loss,
the energy loss, the upper height, and the number of packets.
-/
noncomputable section
open MeasureTheory Filter Finset Real
namespace PacketDecay
open TileScales

/-- One fifth of the exponent of the d-dimensional height. -/
def scale (d t : ℕ) := exp (2*(d:ℝ)*(t:ℝ)^3)

theorem scale_eq (d t : ℕ) : scale d t = height t ^ ((d:ℝ)/5) := by
  unfold scale height
  rw [← Real.exp_mul]
  congr 1
  ring

theorem scale_pow (d t n : ℕ) : scale d t ^ (5*n) = (height t ^ n) ^ d := by
  unfold scale height
  rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_nat_mul]
  push_cast
  congr 1
  ring

theorem ninth (d t : ℕ) : scale d t ^ 9 = exp (18*(d:ℝ)*(t:ℝ)^3) := by
  unfold scale
  rw [← Real.exp_nat_mul]
  push_cast
  congr 1
  ring

variable {Ω : Type*} [MeasurableSpace Ω]

/-- A packet can use any measurable restriction of the ambient space.
The counts g, h, k are the numbers frozen in the respective groups. -/
structure Packet (Ω : Type*) [MeasurableSpace Ω] where
  μ : Measure Ω
  Fg : Ω → ℂ
  Fh : Ω → ℂ
  Fk : Ω → ℂ
  g : ℕ
  h : ℕ
  k : ℕ
  r : ℕ
  x : ℝ
  Z : ℝ
  D : ℝ
  E : ℝ

def contribution (a : Packet Ω) : ℝ :=
  ∫ y, ‖a.Fg y * a.Fh y * a.Fk y‖ ∂a.μ

/-- A and B denote the actual losses at this scale, inclusive of constants.
D and E are the two gcd norms. -/
structure Bounds (a : Packet Ω) (d t : ℕ) (A B C : ℝ) : Prop where
  budget : 2*(a.g+a.h+a.k)-a.g+2 ≤ a.r
  gcdH : 1 ≤ a.D
  gcdK : 1 ≤ a.E
  nonneg : 0 ≤ a.x
  upper : a.x ≤ C * (((height t) ^ (a.g+a.h+a.k)) ^ d * scale d t)
  memH : MemLp a.Fh 2 a.μ
  memK : MemLp a.Fk 2 a.μ
  pointwise : ∀ᵐ y ∂a.μ, ‖a.Fg y‖ ^ 2 ≤ A / (a.D * a.E * a.Z)
  localH : (∫ y, ‖a.Fh y‖ ^ 2 ∂a.μ) ≤ B * a.D *
    (1 + a.x * a.Z / (a.D * (height t ^ (a.r-a.h)) ^ d))
  localK : (∫ y, ‖a.Fk y‖ ^ 2 ∂a.μ) ≤ B * a.E *
    (1 + a.x * a.Z / (a.E * (height t ^ (a.r-a.k)) ^ d))
  globalK : (∫ y, ‖a.Fk y‖ ^ 2 ∂a.μ) ≤ B * (height t ^ a.k) ^ d

/-- The two overlap errors each gain the factor H^(-9d/5). -/
theorem packet {a : Packet Ω} {d t : ℕ} {A B C : ℝ}
    (hA : 0 ≤ A) (hB : 0 < B) (hC : 0 ≤ C) (hz : 0 < a.Z)
    (h : Bounds a d t A B C) :
    contribution a ^ 2 ≤ A * B ^ 2 * (1 / a.Z + 2 * C / exp (18*(d:ℝ)*(t:ℝ)^3)) := by
  rw [← ninth]
  refine OverlapControl.absolute_arc (g := a.g) (h := a.h) (k := a.k) (r := a.r)
    (T := scale d t) (one_le_exp (by positivity)) hC hz h.nonneg h.gcdH h.gcdK ?_
    h.budget hA hB h.memH h.memK h.pointwise ?_ ?_ ?_
  · rw [pow_succ,scale_pow]
    exact h.upper
  · rw [OverlapControl.overlap, scale_pow]
    exact h.localH
  · rw [OverlapControl.overlap, scale_pow]
    exact h.localK
  · rw [scale_pow]
    exact h.globalK

/-- A witness for the far range may be any center in the packet:
D₀ is its residual conductor norm and β a displacement component. -/
def Far (a : Packet Ω) (t : ℕ) (b : ℝ) : Prop :=
  ∃ D₀ β : ℝ, 1 ≤ D₀ ∧ D₀ * max 1 |β| ≤ a.Z ∧
    (exp (b*t) ≤ D₀ ∨ exp (b*t) ≤ |β|)

theorem far_of_height {a : Packet Ω} {t : ℕ} {b D₀ β Dg V : ℝ}
    (hD : 0 < Dg * a.D * a.E) (h₀ : 1 ≤ D₀) (hv : max 1 |β| ≤ V)
    (hx : (Dg * a.D * a.E * D₀) * V ≤ a.x)
    (hz : a.Z = a.x / (Dg * a.D * a.E))
    (hf : exp (b*t) ≤ D₀ ∨ exp (b*t) ≤ |β|) : Far a t b := by
  refine ⟨D₀,β,h₀,?_,hf⟩
  rw [hz, le_div_iff₀ hD, mul_comm, ← mul_assoc]
  exact (mul_le_mul_of_nonneg_left hv (by positivity)).trans hx

theorem Far.lower {a : Packet Ω} {t : ℕ} {b : ℝ} (h : Far a t b) :
    exp (b*t) ≤ a.Z := by
  obtain ⟨D₀,β,h₀,hz,hf⟩ := h
  refine le_trans ?_ hz
  rcases hf with hd | hd
  · exact hd.trans (le_mul_of_one_le_right (zero_le_one.trans h₀) (le_max_left _ _))
  · exact (hd.trans (le_max_right _ _)).trans
      (le_mul_of_one_le_left (by positivity) h₀)


/-- The combined losses in the squared total are two powers from the
packet count, one from (A) and two from (B). The extra unit of exponent
absorbs all fixed constants. -/
def cutoff (p Δ : ℝ) := 2*p + 5*Δ + 1

private theorem cast_atTop (x : ℝ) : ∀ᶠ t : ℕ in atTop, x ≤ (t:ℝ) :=
  (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_ge_atTop x)

theorem cost {d : ℕ} (hd : 1 ≤ d) (p Δ A B C G : ℝ)
    (hA : 0 ≤ A) (hC : 0 ≤ C) :
    ∀ᶠ t : ℕ in atTop, ∀ Z : ℝ, exp (cutoff p Δ * t) ≤ Z →
      (G * exp (Δ*t))^2 * ((A*exp (Δ*t)) * (B*exp (Δ*t))^2 *
        (1 / Z + 2*C / exp (18*(d:ℝ)*(t:ℝ)^3))) ≤ exp (-p*t)^2 := by
  let K := G^2*A*B^2*(1+2*C)
  filter_upwards [cast_atTop 1, cast_atTop (cutoff p Δ), cast_atTop K] with t ht hb hk Z hz
  have hs : exp (cutoff p Δ * t) ≤ exp (18*(d:ℝ)*(t:ℝ)^3) := by
    rw [exp_le_exp]
    have hd' : 1 ≤ (d:ℝ) := by exact_mod_cast hd
    calc
      _ ≤ (t:ℝ)^2 := by rw [sq]; exact mul_le_mul_of_nonneg_right hb (by positivity)
      _ ≤ (t:ℝ)^3 := pow_le_pow_right₀ ht (by decide)
      _ ≤ _ := le_mul_of_one_le_left (by positivity) (by linarith only [hd'])
  have hm : 1 / Z + 2*C / exp (18*(d:ℝ)*(t:ℝ)^3) ≤
      (1+2*C) / exp (cutoff p Δ * t) := by
    rw [add_div]
    exact add_le_add (div_le_div_of_nonneg_left zero_le_one (exp_pos _) hz)
      (div_le_div_of_nonneg_left (by positivity) (exp_pos _) hs)
  have hc : K ≤ exp t :=
    hk.trans ((le_add_of_nonneg_right zero_le_one).trans (add_one_le_exp _))
  refine (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ A*exp (Δ*t) * (B*exp (Δ*t))^2))
    (sq_nonneg _)).trans ?_
  calc
    _ = K * (exp (Δ*t)^5 / exp (cutoff p Δ * t)) := by unfold K; ring
    _ ≤ exp t * (exp (Δ*t)^5 / exp (cutoff p Δ * t)) :=
      mul_le_mul_of_nonneg_right hc (by positivity)
    _ = _ := by
      rw [← Real.exp_nat_mul, ← Real.exp_sub, ← Real.exp_add, ← Real.exp_nat_mul]
      push_cast
      congr 1
      unfold cutoff
      ring

/-- Sum the absolute integrals on all assigned far packets. The cutoff
can be enlarged arbitrarily after the threshold is fixed. There is no
disjointness hypothesis and the measures may vary from packet to packet. -/
theorem sum_bound {d : ℕ} (hd : 1 ≤ d) (p Δ A B C G : ℝ)
    (hA : 0 ≤ A) (hB : 0 < B) (hC : 0 ≤ C) :
    ∀ᶠ t : ℕ in atTop, ∀ {b : ℝ}, cutoff p Δ ≤ b →
      ∀ {ι : Type*} (s : Finset ι) (q : ι → Packet Ω),
        (s.card : ℝ) ≤ G * exp (Δ*t) →
        (∀ i ∈ s, Bounds (q i) d t (A * exp (Δ*t)) (B * exp (Δ*t)) C) →
        (∀ i ∈ s, Far (q i) t b) →
        ∑ i ∈ s, contribution (q i) ≤ exp (-p*t) := by
  filter_upwards [cost hd p Δ A B C G hA hC] with t ht b hb ι s q hs hq hfar
  rcases s.eq_empty_or_nonempty with he | hne
  · rw [he, sum_empty]
    exact (exp_pos _).le
  obtain ⟨i,hi,hmax⟩ := exists_max_image s (fun j => contribution (q j)) hne
  have hz : exp (cutoff p Δ * t) ≤ (q i).Z :=
    (exp_le_exp.mpr (mul_le_mul_of_nonneg_right hb (by positivity))).trans (hfar i hi).lower
  have h := packet (by positivity) (by positivity) hC ((exp_pos _).trans_le hz) (hq i hi)
  have hnonneg : 0 ≤ contribution (q i) := integral_nonneg fun _ => norm_nonneg _
  calc
    _ ≤ ∑ _j ∈ s, contribution (q i) := sum_le_sum hmax
    _ = (s.card:ℝ) * contribution (q i) := by rw [sum_const,nsmul_eq_mul]
    _ ≤ G * exp (Δ*t) * contribution (q i) := mul_le_mul_of_nonneg_right hs hnonneg
    _ ≤ _ := by
      apply le_of_sq_le_sq _ (exp_pos _).le
      rw [mul_pow]
      exact (mul_le_mul_of_nonneg_left h (sq_nonneg _)).trans (ht _ hz)

/-- The packet cap and (A) guarantee integrability of a measurable
target agreeing in modulus with the packet on each piece. The pieces
can overlap and can extend beyond the region being estimated. -/
theorem cover {ι : Type*} {s : Finset ι} {q : ι → Packet Ω} {t d : ℕ} {A B C : ℝ}
    {μ : Measure Ω} {f : Ω → ℂ} {U : Set Ω} (W : ι → Set Ω)
    (hq : ∀ i ∈ s, Bounds (q i) d t A B C)
    (hf : AEStronglyMeasurable f μ) (hU : MeasurableSet U)
    (hw : ∀ i ∈ s, MeasurableSet (W i)) (hc : U ⊆ ⋃ i ∈ s, W i)
    (hμ : ∀ i ∈ s, (q i).μ = μ.restrict (W i))
    (he : ∀ i ∈ s, ∀ᵐ y ∂(q i).μ,
      ‖f y‖ = ‖(q i).Fg y * (q i).Fh y * (q i).Fk y‖) :
    IntegrableOn f U μ ∧ (∫ y in U, ‖f y‖ ∂μ) ≤ ∑ i ∈ s, contribution (q i) := by
  have hin (i) (hi : i ∈ s) : IntegrableOn f (W i) μ := by
    have hb := hq i hi
    have hfm : AEStronglyMeasurable f (q i).μ := by
      rw [hμ i hi]
      exact hf.restrict
    rw [IntegrableOn, ← hμ i hi]
    refine ((hb.memH.norm.integrable_mul hb.memK.norm).const_mul
      (Real.sqrt (A / ((q i).D * (q i).E * (q i).Z)))).mono' hfm ?_
    filter_upwards [he i hi,hb.pointwise] with y hy hp
    rw [hy,norm_mul,norm_mul,mul_assoc]
    exact mul_le_mul_of_nonneg_right (Real.le_sqrt_of_sq_le hp) (by positivity)
  have hi : IntegrableOn f U μ :=
    (integrableOn_finset_iUnion.mpr hin).mono_set hc
  let g := fun y => ‖f y‖
  let v := fun i => (W i).indicator g
  have hv (i) (hi : i ∈ s) : Integrable (v i) μ :=
    IntegrableOn.integrable_indicator (hin i hi).norm (hw i hi)
  refine ⟨hi,?_⟩
  change (∫ y in U, g y ∂μ) ≤ _
  rw [← integral_indicator hU]
  refine (integral_mono (IntegrableOn.integrable_indicator hi.norm hU) (integrable_finset_sum s hv) ?_).trans ?_
  · intro y
    have hn (i) (_ : i ∈ s) : 0 ≤ v i y :=
      Set.indicator_nonneg (fun _ _ => norm_nonneg _) _
    by_cases hy : y ∈ U
    · obtain ⟨i,his,hw'⟩ := Set.mem_iUnion₂.mp (hc hy)
      rw [Set.indicator_of_mem hy]
      exact (Set.indicator_of_mem hw' g).symm.le.trans (single_le_sum hn his)
    · rw [Set.indicator_of_notMem hy]
      exact sum_nonneg hn
  · rw [integral_finset_sum s hv]
    refine le_of_eq (sum_congr rfl fun i his => ?_)
    unfold v contribution
    rw [integral_indicator (hw i his), ← hμ i his]
    exact integral_congr_ae (he i his)

/-- Absolute integral on the entire far region. For the intended
application μ includes the common factor Y^d. The quantitative bound
also holds on every measurable subset of the same region. -/
theorem bound {d : ℕ} (hd : 1 ≤ d) (p Δ A B C G : ℝ)
    (hA : 0 ≤ A) (hB : 0 < B) (hC : 0 ≤ C) :
    ∀ᶠ t : ℕ in atTop, ∀ {b : ℝ}, cutoff p Δ ≤ b →
      ∀ {ι : Type*} (s : Finset ι) (q : ι → Packet Ω),
        (s.card : ℝ) ≤ G * exp (Δ*t) →
        (∀ i ∈ s, Bounds (q i) d t (A * exp (Δ*t)) (B * exp (Δ*t)) C) →
        (∀ i ∈ s, Far (q i) t b) →
        ∀ {μ : Measure Ω} {f : Ω → ℂ} {U : Set Ω} (W : ι → Set Ω),
        AEStronglyMeasurable f μ → MeasurableSet U →
        (∀ i ∈ s, MeasurableSet (W i)) → U ⊆ ⋃ i ∈ s, W i →
        (∀ i ∈ s, (q i).μ = μ.restrict (W i)) →
        (∀ i ∈ s, ∀ᵐ y ∂(q i).μ, ‖f y‖ = ‖(q i).Fg y * (q i).Fh y * (q i).Fk y‖) →
        IntegrableOn f U μ ∧ (∫ y in U, ‖f y‖ ∂μ) ≤ exp (-p*t) ∧
          ‖∫ y in U, f y ∂μ‖ ≤ exp (-p*t) := by
  filter_upwards [sum_bound (Ω := Ω) hd p Δ A B C G hA hB hC]
    with t ht b hb ι s q hs hq hfar μ f U W hf hU hw hc hμ he
  obtain ⟨hi,hu⟩ := cover W hq hf hU hw hc hμ he
  have hl := hu.trans (ht hb s q hs hq hfar)
  exact ⟨hi,hl,(norm_integral_le_integral_norm _).trans hl⟩

end PacketDecay
#print axioms PacketDecay.scale_eq
#print axioms PacketDecay.scale_pow
#print axioms PacketDecay.ninth
#print axioms PacketDecay.packet
#print axioms PacketDecay.far_of_height
#print axioms PacketDecay.Far.lower
#print axioms PacketDecay.cost
#print axioms PacketDecay.sum_bound
#print axioms PacketDecay.cover
#print axioms PacketDecay.bound
