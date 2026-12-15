import ShiftedMain

/-!
# The full archimedean integral in integral-basis coordinates

In this coordinate system both sides carry product Lebesgue measure.
Transfer to Euclidean space preserves that measure, and the positive
sign of the phase gives the inverse Fourier transform. An integrable
density need only be continuous at zero.
-/
noncomputable section
open NumberField Finset MeasureTheory WeightFive.FourierCount
open scoped Classical FourierTransform RealInnerProductSpace
namespace TargetValue
open MainData GlobalSieve CenterFamily ShiftedMain
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 200000

section Inversion
variable {J : Type*} [Fintype J]

def char (β v : J → ℝ) : ℂ := Complex.exp (↑(2 * Real.pi * ∑ j, β j * v j) * Complex.I)

theorem norm_char (β v : J → ℝ) : ‖char β v‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

theorem char_add (β v w : J → ℝ) : char β (v+w) = char β v * char β w := by
  simp only [char, Pi.add_apply, mul_add, sum_add_distrib, Complex.ofReal_add, add_mul,
    Complex.exp_add]

/-- Fourier inversion at zero for the positive character in Cartesian
coordinates, with no change to product Lebesgue measure. -/
theorem inversion {ρ g : (J → ℝ) → ℂ} (hρ : Integrable ρ) (h0 : ContinuousAt ρ 0)
    (hg : ∀ β, g β = ∫ v, ρ v * char β v) (hi : Integrable g) :
    (∫ β, g β) = ρ 0 := by
  let e := EuclideanSpace.measurableEquiv J
  have he := EuclideanSpace.volume_preserving_measurableEquiv J
  let f : EuclideanSpace ℝ J → ℂ := ρ ∘ e
  have hf : Integrable f := he.integrable_comp_of_integrable hρ
  have hc : ContinuousAt f 0 := by
    have h : Continuous e := PiLp.continuous_ofLp _ _
    have h0' : ContinuousAt ρ (e (0 : EuclideanSpace ℝ J)) := h0
    exact h0'.comp h.continuousAt
  have hF : g ∘ e = 𝓕⁻ f := by
    ext1 w
    rw [Function.comp_apply,hg,← he.integral_comp',Real.fourierIntegralInv_eq']
    apply integral_congr_ae
    refine Filter.Eventually.of_forall fun v => ?_
    have hr (a b : ℝ) : ⟪a,b⟫ = b * a := by simp
    simp only [char, smul_eq_mul, PiLp.inner_apply,hr]
    exact mul_comm _ _
  have hi' : Integrable (𝓕⁻ f) := hF ▸ he.integrable_comp_of_integrable hi
  have hiF : Integrable (𝓕 f) := by
    simpa only [Real.fourierIntegralInv_eq_fourierIntegral_neg, neg_neg] using hi'.comp_neg
  have hv := hf.fourier_inversion_inv hiF hc
  rw [← he.integral_comp' g]
  change (∫ β, (g ∘ e) β) = f 0
  rw [hF]
  simpa [Real.fourierIntegral_eq] using hv

end Inversion

variable {F : Type} [Field F] [NumberField F] {C : Type*} [Fintype C]
    {P : Family (Axis F) C} {S : C → Finset (𝓞 F)}
    {k l m : ℕ} {T : Finset C} {L X : ℝ} {d : Coeff F}

theorem full (H : ℝ) (e : Choice d S X)
    (x : Test F P k (e.B ∪ e.D) L) (y : Test F P l (e.A ∪ e.D) L)
    (z : Test F P m (e.A ∪ e.B) L) {ρ : (Axis F → ℝ) → ℂ}
    (hρ : Integrable ρ) (h0 : ContinuousAt ρ 0)
    (hchar : ∀ β, mean H e.A.card (freeze d.a e.A e.u) x β *
      mean H e.B.card (freeze d.b e.B e.u) y β *
      mean H e.D.card (freeze d.c e.D e.u) z β = ∫ v, ρ v * char β v)
    (hi : Integrable (target H e x y z)) :
    (∫ β, target H e x y z β) = series d * ρ 0 := by
  refine inversion (hρ.const_mul (series d)) (continuousAt_const.mul h0) ?_ hi
  intro β
  rw [target,hchar,mul_comm _ (series d),← integral_const_mul]
  simp only [mul_assoc]

/-- The mixed product expressed in the same integral-basis coordinates as
the frequency variable. -/
def location (H : ℝ) (s : ℕ) (a : 𝓞 F) (u : Option (Fin k) → Axis F → ℝ) :=
  (TileApprox.chart F).symm (RealShift.coeff H s a * ∏ j, TileApprox.chart F (u j))

/-- The weighted law of a single product in integral-basis coordinates. -/
def block (H : ℝ) (s : ℕ) (a : 𝓞 F) (x : Test F P k T L) (φ : (Axis F → ℝ) → ℂ) :=
  ∫ u, x.Z u * φ (location H s a u)
    ∂Measure.pi (fun j => P.μ (BlockIntegral.label x.i x.j j))

theorem block_char (H : ℝ) (s : ℕ) (a : 𝓞 F) (x : Test F P k T L) (β : Axis F → ℝ) :
    block H s a x (char β) = mean H s a x β := by
  unfold block mean
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun u => ?_
  simp only [char, location, DisplacedPhase.phase, RealShift.dual,
    ContinuousLinearMap.sum_apply,ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe,ContinuousLinearMap.proj_apply,smul_eq_mul]

private theorem block_shift (H : ℝ) (s : ℕ) (a : 𝓞 F) (x : Test F P k T L)
    (β w : Axis F → ℝ) :
    block H s a x (fun v => char β (w + v)) = char β w * mean H s a x β := by
  rw [← block_char]
  unfold block
  rw [← integral_const_mul]
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun u => ?_
  simp only [char_add]
  ring

private theorem block_mul (H : ℝ) (s : ℕ) (a : 𝓞 F) (x : Test F P k T L)
    (φ : (Axis F → ℝ) → ℂ) (c : ℂ) :
    block H s a x (fun v => φ v * c) = block H s a x φ * c := by
  unfold block
  rw [← integral_mul_const]
  simp only [mul_assoc]

/-- Test the weighted law of the sum of three products. -/
def push (H : ℝ) (e : Choice d S X)
    (x : Test F P k (e.B ∪ e.D) L) (y : Test F P l (e.A ∪ e.D) L)
    (z : Test F P m (e.A ∪ e.B) L) (φ : (Axis F → ℝ) → ℂ) :=
  block H e.A.card (freeze d.a e.A e.u) x fun u =>
    block H e.B.card (freeze d.b e.B e.u) y fun v =>
      block H e.D.card (freeze d.c e.D e.u) z fun w => φ (u + v + w)

theorem push_char (H : ℝ) (e : Choice d S X)
    (x : Test F P k (e.B ∪ e.D) L) (y : Test F P l (e.A ∪ e.D) L)
    (z : Test F P m (e.A ∪ e.B) L) (β : Axis F → ℝ) :
    push H e x y z (char β) =
      mean H e.A.card (freeze d.a e.A e.u) x β *
      mean H e.B.card (freeze d.b e.B e.u) y β *
      mean H e.D.card (freeze d.c e.D e.u) z β := by
  unfold push
  simp_rw [block_shift, block_mul, block_shift, block_mul, block_char]

/-- A density identity tested only on bounded continuous functions
identifies the full main term. -/
theorem of_tests (H : ℝ) (e : Choice d S X)
    (x : Test F P k (e.B ∪ e.D) L) (y : Test F P l (e.A ∪ e.D) L)
    (z : Test F P m (e.A ∪ e.B) L) {ρ : (Axis F → ℝ) → ℂ}
    (hρ : Integrable ρ) (h0 : ContinuousAt ρ 0)
    (htest : ∀ φ : (Axis F → ℝ) → ℂ, Continuous φ → (∀ v, ‖φ v‖ ≤ 1) →
      push H e x y z φ = ∫ v, ρ v * φ v)
    (hi : Integrable (target H e x y z)) :
    (∫ β, target H e x y z β) = series d * ρ 0 := by
  refine full H e x y z hρ h0 ?_ hi
  intro β
  rw [← push_char]
  exact htest (char β) (by unfold char; fun_prop) (fun v => (norm_char β v).le)

end TargetValue
#print axioms TargetValue.norm_char
#print axioms TargetValue.char_add
#print axioms TargetValue.inversion
#print axioms TargetValue.full
#print axioms TargetValue.block_char
#print axioms TargetValue.push_char
#print axioms TargetValue.of_tests
