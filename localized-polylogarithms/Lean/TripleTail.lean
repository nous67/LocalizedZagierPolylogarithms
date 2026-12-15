import FirstDecay
import Autocorrelation

/-!
# Truncating a product of three Fourier transforms

Only the first factor needs a quantitative decay bound. The other
two factors enter through their square integrals. This works in any
finite dimension and for a measurable frequency window containing a
ball, with no regularity requirement on its boundary.
-/
noncomputable section
open MeasureTheory Set Metric
open scoped FourierTransform RealInnerProductSpace

namespace TripleTail

section General
variable {W : Type*} [TopologicalSpace W] [T2Space W] [MeasurableSpace W]
    [OpensMeasurableSpace W] {μ : Measure W} [IsLocallyFiniteMeasure μ]
    {K U : Set W} {f g h : W → ℂ} {A : ℝ}

/-- The elementary pointwise majorant for the three factors. -/
theorem product {a b c : ℂ} (ha : ‖a‖ ≤ A) :
    ‖a*b*c‖ ≤ A * (‖b‖^2 + ‖c‖^2) := by
  rw [norm_mul,norm_mul,mul_assoc]
  refine mul_le_mul ha ?_ (by positivity) ((norm_nonneg _).trans ha)
  nlinarith only [sq_nonneg (‖b‖-‖c‖),mul_nonneg (norm_nonneg b) (norm_nonneg c)]

/-- An absolute integral bound on the complement, valid also for an
unbounded window. Integrability on the interior follows from compactness. -/
theorem outside (hK : IsCompact K) (hu : MeasurableSet U) (hsub : K ⊆ U)
    (hc : Continuous (fun w => f w * g w * h w)) (hA : 0 ≤ A)
    (hb : ∀ w ∉ K, ‖f w‖ ≤ A)
    (hg : Integrable (fun w => ‖g w‖^2) μ) (hh : Integrable (fun w => ‖h w‖^2) μ) :
    Integrable (fun w => f w * g w * h w) μ ∧
    (∫ w in Uᶜ, ‖f w * g w * h w‖ ∂μ) ≤
      A * ((∫ w, ‖g w‖^2 ∂μ) + ∫ w, ‖h w‖^2 ∂μ) := by
  let G := fun w => A * (‖g w‖^2 + ‖h w‖^2)
  have hi : Integrable G μ := (hg.add hh).const_mul A
  have hp (w : W) : 0 ≤ G w := by unfold G; positivity
  have he (w) (hw : w ∈ Kᶜ) : ‖f w * g w * h w‖ ≤ G w := product (hb w hw)
  have ht : IntegrableOn (fun w => f w * g w * h w) Kᶜ μ := by
    refine hi.integrableOn.mono' hc.aestronglyMeasurable ?_
    exact (ae_restrict_iff' hK.measurableSet.compl).mpr (Filter.Eventually.of_forall he)
  have hmain : IntegrableOn (fun w => f w * g w * h w) K μ :=
    hc.continuousOn.integrableOn_compact hK
  have hall : Integrable (fun w => f w * g w * h w) μ := by simpa using hmain.union ht
  refine ⟨hall, ?_⟩
  refine (setIntegral_mono_on hall.norm.integrableOn hi.integrableOn hu.compl
    (fun w hw => he w (compl_subset_compl.mpr hsub hw))).trans ?_
  refine (setIntegral_le_integral hi (Filter.Eventually.of_forall hp)).trans_eq ?_
  unfold G
  rw [integral_const_mul,integral_add hg hh]

/-- The error for a general continuous product, given the uniform
bound on the first factor off a compact set and two square integrals. -/
theorem truncate (hK : IsCompact K) (hu : MeasurableSet U) (hsub : K ⊆ U)
    (hc : Continuous (fun w => f w * g w * h w)) (hA : 0 ≤ A)
    (hb : ∀ w ∉ K, ‖f w‖ ≤ A)
    (hg : Integrable (fun w => ‖g w‖^2) μ) (hh : Integrable (fun w => ‖h w‖^2) μ) :
    Integrable (fun w => f w * g w * h w) μ ∧
    ‖(∫ w in U, f w * g w * h w ∂μ) - ∫ w, f w * g w * h w ∂μ‖ ≤
      A * ((∫ w, ‖g w‖^2 ∂μ) + ∫ w, ‖h w‖^2 ∂μ) := by
  obtain ⟨hi,he⟩ := outside hK hu hsub hc hA hb hg hh
  refine ⟨hi, ?_⟩
  rw [norm_sub_rev, ← setIntegral_compl hu hi]
  exact (norm_integral_le_integral_norm _).trans he

end General

section Functional
variable {V : Type*} [NormedAddCommGroup V] [ProperSpace V]
    [MeasurableSpace V] [OpensMeasurableSpace V] {μ : Measure V} [IsLocallyFiniteMeasure μ]
    {F G H : V → ℂ} {L E T K : ℝ} {U : Set V}

/-- The first transform may have a scale-dependent decay threshold.
This version works with any locally finite measure on a proper normed
group, including the supremum norm on a finite product of real lines. -/
theorem functional_from (hf : Continuous F) (hg : Continuous G) (hh : Continuous H)
    (hL : 0 ≤ L) (hk : 0 < K) (hd : ∀ w, K ≤ ‖w‖ → ‖F w‖ ≤ L/‖w‖)
    (ig : Integrable (fun w => ‖G w‖^2) μ) (ih : Integrable (fun w => ‖H w‖^2) μ)
    (bg : (∫ w, ‖G w‖^2 ∂μ) ≤ E) (bh : (∫ w, ‖H w‖^2 ∂μ) ≤ E)
    (ht : K ≤ T) (hu : MeasurableSet U) (hsub : closedBall (0 : V) T ⊆ U) :
    Integrable (fun w => F w * G w * H w) μ ∧
    ‖(∫ w in U, F w * G w * H w ∂μ) - ∫ w, F w * G w * H w ∂μ‖ ≤ L/T * (E+E) := by
  have ht' := hk.trans_le ht
  have hA := div_nonneg hL ht'.le
  have hb (w : V) (hw : w ∉ closedBall (0 : V) T) : ‖F w‖ ≤ L/T := by
    have hw' : T < ‖w‖ := by simpa only [mem_closedBall,dist_zero_right,not_le] using hw
    exact (hd w (ht.trans hw'.le)).trans (div_le_div_of_nonneg_left hL ht' hw'.le)
  obtain ⟨hi,he⟩ := truncate (isCompact_closedBall _ _) hu hsub ((hf.mul hg).mul hh)
    hA hb ig ih
  exact ⟨hi,he.trans (mul_le_mul_of_nonneg_left (add_le_add bg bh) hA)⟩

/-- The unit threshold form for three continuous functions. -/
theorem functional (hf : Continuous F) (hg : Continuous G) (hh : Continuous H)
    (hL : 0 ≤ L) (hd : ∀ w, 1 ≤ ‖w‖ → ‖F w‖ ≤ L/‖w‖)
    (ig : Integrable (fun w => ‖G w‖^2) μ) (ih : Integrable (fun w => ‖H w‖^2) μ)
    (bg : (∫ w, ‖G w‖^2 ∂μ) ≤ E) (bh : (∫ w, ‖H w‖^2 ∂μ) ≤ E)
    (ht : 1 ≤ T) (hu : MeasurableSet U) (hsub : closedBall (0 : V) T ⊆ U) :
    Integrable (fun w => F w * G w * H w) μ ∧
    ‖(∫ w in U, F w * G w * H w ∂μ) - ∫ w, F w * G w * H w ∂μ‖ ≤ L/T * (E+E) :=
  functional_from hf hg hh hL zero_lt_one hd ig ih bg bh ht hu hsub

end Functional

section Fourier
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ V]
    {f g h : V → ℂ} {R L T : ℝ} {U : Set V}

private theorem transform (hf : Continuous f) (hs : HasCompactSupport f) :
    Continuous (𝓕 f) :=
  VectorFourier.fourierIntegral_continuous (L := innerₗ V)
    Real.continuous_fourierChar continuous_inner (hf.integrable_of_hasCompactSupport hs)

omit [MeasurableSpace V] [BorelSpace V] in
private theorem compact_support (hs : ∀ x : V, R < ‖x‖ → f x = 0) : HasCompactSupport f := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : V) R) ?_
  intro x hx
  rw [mem_closedBall, dist_zero_right]
  exact le_of_not_gt fun ht => hx (hs x ht)

/-- The finite-dimensional estimate before identifying the square
integrals by Plancherel. The half-period translation gives a factor four. -/
theorem of_energy (hf : Continuous f) (hs : ∀ x : V, R < ‖x‖ → f x = 0)
    (hL : 0 ≤ L) (hl : ∀ x y, ‖f x - f y‖ ≤ L * ‖x-y‖)
    (hg : Continuous g) (hgs : HasCompactSupport g)
    (hh : Continuous h) (hhs : HasCompactSupport h)
    (ht : 1 ≤ T) (hu : MeasurableSet U) (hsub : closedBall (0 : V) T ⊆ U)
    (eg : Integrable (fun w => ‖𝓕 g w‖^2)) (eh : Integrable (fun w => ‖𝓕 h w‖^2)) :
    Integrable (fun w => 𝓕 f w * 𝓕 g w * 𝓕 h w) ∧
    ‖(∫ w in U, 𝓕 f w * 𝓕 g w * 𝓕 h w) - ∫ w, 𝓕 f w * 𝓕 g w * 𝓕 h w‖ ≤
      volume.real (closedBall (0 : V) (R+1)) * L / (4*T) *
        ((∫ w, ‖𝓕 g w‖^2) + ∫ w, ‖𝓕 h w‖^2) := by
  have hc := ((transform hf (compact_support hs)).mul (transform hg hgs)).mul (transform hh hhs)
  have ht' := zero_lt_one.trans_le ht
  have hm := mul_nonneg (measureReal_nonneg (μ := (volume : Measure V))
    (s := closedBall (0 : V) (R+1))) hL
  refine truncate (isCompact_closedBall _ _) hu hsub hc
    (div_nonneg hm (by positivity)) ?_ eg eh
  intro w hw
  have ht₀ : T < ‖w‖ := by simpa only [mem_closedBall,dist_zero_right,not_le] using hw
  exact (FirstDecay.sharp hf hs hl (ht.trans ht₀.le)).trans
    (div_le_div_of_nonneg_left hm (by positivity) (by linarith only [ht₀]))

/-- Quantitative truncation with the half-period translation constant
retained. The two energies on the right are in the original variables. -/
theorem quarter (hf : Continuous f) (hs : ∀ x : V, R < ‖x‖ → f x = 0)
    (hL : 0 ≤ L) (hl : ∀ x y, ‖f x - f y‖ ≤ L * ‖x-y‖)
    (hg : Continuous g) (hgs : HasCompactSupport g)
    (hh : Continuous h) (hhs : HasCompactSupport h)
    (ht : 1 ≤ T) (hu : MeasurableSet U) (hsub : closedBall (0 : V) T ⊆ U) :
    Integrable (fun w => 𝓕 f w * 𝓕 g w * 𝓕 h w) ∧
    ‖(∫ w in U, 𝓕 f w * 𝓕 g w * 𝓕 h w) - ∫ w, 𝓕 f w * 𝓕 g w * 𝓕 h w‖ ≤
      volume.real (closedBall (0 : V) (R+1)) * L / (4*T) *
        ((∫ x, ‖g x‖^2) + ∫ x, ‖h x‖^2) := by
  obtain ⟨ig,eg⟩ := Autocorrelation.energy g hg hgs
  obtain ⟨ih,eh⟩ := Autocorrelation.energy h hh hhs
  rw [← eg, ← eh]
  exact of_energy hf hs hL hl hg hgs hh hhs ht hu hsub ig ih

/-- Only the first density requires Lipschitz regularity. -/
theorem bound (hf : Continuous f) (hs : ∀ x : V, R < ‖x‖ → f x = 0)
    (hL : 0 ≤ L) (hl : ∀ x y, ‖f x - f y‖ ≤ L * ‖x-y‖)
    (hg : Continuous g) (hgs : HasCompactSupport g)
    (hh : Continuous h) (hhs : HasCompactSupport h)
    (ht : 1 ≤ T) (hu : MeasurableSet U) (hsub : closedBall (0 : V) T ⊆ U) :
    Integrable (fun w => 𝓕 f w * 𝓕 g w * 𝓕 h w) ∧
    ‖(∫ w in U, 𝓕 f w * 𝓕 g w * 𝓕 h w) - ∫ w, 𝓕 f w * 𝓕 g w * 𝓕 h w‖ ≤
      volume.real (closedBall (0 : V) (R+1)) * L / T *
        ((∫ x, ‖g x‖^2) + ∫ x, ‖h x‖^2) := by
  obtain ⟨hi,he⟩ := quarter hf hs hL hl hg hgs hh hhs ht hu hsub
  refine ⟨hi,he.trans (mul_le_mul_of_nonneg_right ?_ ?_)⟩
  · exact div_le_div_of_nonneg_left (mul_nonneg measureReal_nonneg hL)
      (zero_lt_one.trans_le ht) (by linarith only [ht])
  · exact add_nonneg (integral_nonneg (fun _ => sq_nonneg _))
      (integral_nonneg (fun _ => sq_nonneg _))

theorem support (hf : Continuous f) (hs : Function.support f ⊆ closedBall (0 : V) R)
    (hL : 0 ≤ L) (hl : ∀ x y, ‖f x - f y‖ ≤ L * ‖x-y‖)
    (hg : Continuous g) (hgs : HasCompactSupport g)
    (hh : Continuous h) (hhs : HasCompactSupport h)
    (ht : 1 ≤ T) (hu : MeasurableSet U) (hsub : closedBall (0 : V) T ⊆ U) :
    Integrable (fun w => 𝓕 f w * 𝓕 g w * 𝓕 h w) ∧
    ‖(∫ w in U, 𝓕 f w * 𝓕 g w * 𝓕 h w) - ∫ w, 𝓕 f w * 𝓕 g w * 𝓕 h w‖ ≤
      volume.real (closedBall (0 : V) (R+1)) * L / T *
        ((∫ x, ‖g x‖^2) + ∫ x, ‖h x‖^2) := by
  refine bound hf ?_ hL hl hg hgs hh hhs ht hu hsub
  intro x hx
  by_contra hne
  exact hx.not_ge (by simpa only [mem_closedBall,dist_zero_right] using hs hne)

end Fourier
end TripleTail
#print axioms TripleTail.product
#print axioms TripleTail.outside
#print axioms TripleTail.truncate
#print axioms TripleTail.of_energy
#print axioms TripleTail.functional_from
#print axioms TripleTail.functional
#print axioms TripleTail.quarter
#print axioms TripleTail.bound
#print axioms TripleTail.support
