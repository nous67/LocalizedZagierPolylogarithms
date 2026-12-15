import ContinuousCenter
import ProductPhase

/-!
# Continuous displacement curves for the center integrals

For every coefficient and every continuous family of bounded frequencies,
the product phase modulates a single coupled test without changing its
labels. A continuous retraction to the box lets us impose the frequency
bound and continuity only on the region of integration.
-/

noncomputable section
open NumberField Finset Filter Real Module.Free
open NumberField.mixedEmbedding (mixedSpace)
open scoped Classical

namespace PhaseCurve
open ContinuousCenter DisplacedPhase MainData GlobalSieve CenterIntegral
set_option maxHeartbeats 1200000

variable {C J : Type*} [Fintype C]

/-- Coordinatewise retraction onto the closed displacement box. -/
def clip (B : ℝ) (t : ℕ) (u : J → ℝ) (j : J) : ℝ :=
  max (-exp (B*t)) (min (exp (B*t)) (u j))

theorem clip_continuous (B : ℝ) (t : ℕ) :
    Continuous (clip (J := J) B t) :=
  continuous_pi fun j => continuous_const.max (continuous_const.min (continuous_apply j))

theorem clip_mem (B : ℝ) (t : ℕ) (u : J → ℝ) : clip B t u ∈ box J B t :=
  ⟨fun _ => le_max_left _ _, fun _ =>
    max_le (neg_le_self (exp_pos _).le) (min_le_left _ _)⟩

theorem clip_eq {B : ℝ} {t : ℕ} {u : J → ℝ} (hu : u ∈ box J B t) :
    clip B t u = u := by
  funext j
  exact (congrArg (max (-exp (B*t))) (min_eq_right (hu.2 j))).trans (max_eq_right (hu.1 j))

theorem phase_continuous {F : Type} [Field F] [NumberField F]
    {f : (J → ℝ) → mixedSpace F →L[ℝ] ℝ} (hf : Continuous f) (z : mixedSpace F) :
    Continuous (fun u => phase (f u) z) := by
  have hv : Continuous (fun u => f u z) :=
    Continuous.clm_apply (f := f) (g := fun _ => z) hf continuous_const
  unfold phase
  exact Complex.continuous_exp.comp
    ((Complex.continuous_ofReal.comp (continuous_const.mul hv)).mul continuous_const)

/-- The threshold is uniform in the forbidden labels and the entire
continuous family of frequencies. -/
theorem eventual (F : Type) [Field F] [NumberField F]
    (P : Family (ChooseBasisIndex ℤ (𝓞 F)) C) (J : Type*) (k : ℕ) (R b : ℝ) :
    ∀ᶠ t : ℕ in atTop, ∀ {T : Finset C} (x : Test F P k T (exp (b*t)))
      (A : mixedSpace F) (f : (J → ℝ) → mixedSpace F →L[ℝ] ℝ),
      ‖A‖ ≤ R → Continuous f → (∀ u, ‖f u‖ ≤ exp (b*t)) →
      ∃ v : Curve F P J k T (exp ((b+1)*t)), v.i = x.i ∧ v.j = x.j ∧
        ∀ u y, v.Z u y = x.Z y * phase (f u) (A * ∏ r, TileApprox.chart F (y r)) := by
  filter_upwards [ProductPhase.eventual F P k R b] with t ht T x A f hA hf hbound
  let Z := fun u y => x.Z y * phase (f u) (A * ∏ r, TileApprox.chart F (y r))
  refine ⟨⟨x.i,x.j,Z,x.count,x.head,x.tail,?_,?_,?_⟩,rfl,rfl,fun _ _ => rfl⟩
  · intro u y hy
    unfold Z
    rw [norm_mul,norm_phase,mul_one]
    exact x.norm _ hy
  · intro u y hy z hz
    obtain ⟨w,hi,hj,hw⟩ := ht x A (f u) hA (hbound u)
    have hl := w.lip
    rw [hi,hj] at hl
    exact (by simpa only [hw] using hl y hy z hz)
  · intro y
    exact continuous_const.mul (phase_continuous hf _)

/-- Continuity and the frequency bound can be restricted to the box.
Outside it we evaluate at the clipped parameter. -/
theorem on_box (F : Type) [Field F] [NumberField F]
    (P : Family (ChooseBasisIndex ℤ (𝓞 F)) C) (J : Type*) (k : ℕ) (R b B : ℝ) :
    ∀ᶠ t : ℕ in atTop, ∀ {T : Finset C} (x : Test F P k T (exp (b*t)))
      (A : mixedSpace F) (f : (J → ℝ) → mixedSpace F →L[ℝ] ℝ),
      ‖A‖ ≤ R → ContinuousOn f (box J B t) → (∀ u ∈ box J B t, ‖f u‖ ≤ exp (b*t)) →
      ∃ v : Curve F P J k T (exp ((b+1)*t)), v.i = x.i ∧ v.j = x.j ∧
        ∀ u ∈ box J B t, ∀ y,
          v.Z u y = x.Z y * phase (f u) (A * ∏ r, TileApprox.chart F (y r)) := by
  filter_upwards [eventual F P J k R b] with t ht T x A f hA hf hbound
  obtain ⟨v,hi,hj,hv⟩ := ht x A (f ∘ clip B t) hA
    (hf.comp_continuous (clip_continuous _ _) (clip_mem _ _))
    (fun u => hbound _ (clip_mem B t u))
  refine ⟨v,hi,hj,fun u hu y => ?_⟩
  rw [hv,Function.comp_apply,clip_eq hu]

/-- A fixed linear parametrization of frequencies requires only a strict
gap between the box exponent and the input test exponent. -/
theorem linear_bound {F : Type} [Field F] [NumberField F] [Fintype J]
    (f : (J → ℝ) →L[ℝ] (mixedSpace F →L[ℝ] ℝ)) {b B : ℝ} (hb : B < b) :
    ∀ᶠ t : ℕ in atTop, ∀ u ∈ box J B t, ‖f u‖ ≤ exp (b*t) := by
  have hlim : Tendsto (fun t : ℕ => exp ((b-B)*t)) atTop atTop :=
    Real.tendsto_exp_atTop.comp
      (tendsto_natCast_atTop_atTop.const_mul_atTop (sub_pos.mpr hb))
  filter_upwards [hlim.eventually (eventually_ge_atTop ‖f‖)] with t ht u hu
  have h : ‖u‖ ≤ exp (B*t) := by
    apply (pi_norm_le_iff_of_nonneg (exp_pos _).le).mpr
    intro j
    rw [Real.norm_eq_abs]
    exact abs_le.mpr ⟨hu.1 j, hu.2 j⟩
  refine (f.le_opNorm _).trans ((mul_le_mul ht h (norm_nonneg _) (exp_pos _).le).trans_eq ?_)
  rw [← Real.exp_add, ← add_mul, sub_add_cancel]

/-- In particular the true linear phase on the box extends to a
globally admissible curve with the original test labels. -/
theorem linear_box (F : Type) [Field F] [NumberField F]
    (P : Family (ChooseBasisIndex ℤ (𝓞 F)) C) (J : Type*) [Fintype J] (k : ℕ) (R : ℝ)
    (f : (J → ℝ) →L[ℝ] (mixedSpace F →L[ℝ] ℝ)) {b B : ℝ} (hb : B < b) :
    ∀ᶠ t : ℕ in atTop, ∀ {T : Finset C} (x : Test F P k T (exp (b*t)))
      (A : mixedSpace F), ‖A‖ ≤ R →
      ∃ v : Curve F P J k T (exp ((b+1)*t)), v.i = x.i ∧ v.j = x.j ∧
        ∀ u ∈ box J B t, ∀ y,
          v.Z u y = x.Z y * phase (f u) (A * ∏ r, TileApprox.chart F (y r)) := by
  filter_upwards [on_box F P J k R b B, linear_bound f hb] with t ht h T x A hA
  exact ht x A f hA f.continuous.continuousOn h

end PhaseCurve
#print axioms PhaseCurve.clip_continuous
#print axioms PhaseCurve.clip_mem
#print axioms PhaseCurve.clip_eq
#print axioms PhaseCurve.phase_continuous
#print axioms PhaseCurve.eventual
#print axioms PhaseCurve.on_box
#print axioms PhaseCurve.linear_bound
#print axioms PhaseCurve.linear_box
