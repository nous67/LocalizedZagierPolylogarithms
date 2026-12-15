import ShiftedMain

/-!
# Removing the frequency cutoff from the archimedean main term

The displacement space carries the integral-coordinate supremum norm
and product Lebesgue measure. The Haar radial formula in that norm
bounds the complement of the actual box. Decay of one block suffices.
The other two mean bounds follow from the test normalization.
-/
noncomputable section
open NumberField Finset Real Filter Module.Free MeasureTheory WeightFive.FourierCount
open scoped Classical
namespace TargetIntegral
open MainData GlobalSieve CenterFamily TileScales ShiftedMain CenterIntegral
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000

section Radial
open Set Metric
variable (J : Type*) [Fintype J]

def factor (κ : ℝ) : ℝ :=
  (Fintype.card J : ℝ) * volume.real (ball (0 : J → ℝ) 1) / (κ - Fintype.card J)

theorem box_eq (b : ℝ) (t : ℕ) :
    box J b t = closedBall (0 : J → ℝ) (exp (b*t)) := by
  unfold CenterIntegral.box
  ext x
  rw [Set.mem_Icc, mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (exp_pos _).le]
  simp only [Real.norm_eq_abs, abs_le, forall_and]
  rfl

/-- Exact radial tail in the norm of the product coordinates. -/
theorem radial [Nonempty J] {R κ : ℝ} (hR : 0 < R) (hk : (Fintype.card J : ℝ) < κ) :
    IntegrableOn (fun β : J → ℝ => ‖β‖ ^ (-κ)) (closedBall (0 : J → ℝ) R)ᶜ ∧
    (∫ β in (closedBall (0 : J → ℝ) R)ᶜ, ‖β‖ ^ (-κ)) =
      factor J κ * R ^ ((Fintype.card J : ℝ) - κ) := by
  let q := (Fintype.card J : ℝ) - 1 - κ
  let g := (Ioi R).indicator (fun r : ℝ => r ^ (-κ))
  have hq : q < -1 := by unfold q; linarith
  have hg : (closedBall (0 : J → ℝ) R)ᶜ.indicator (fun β : J → ℝ => ‖β‖ ^ (-κ)) =
      (fun β : J → ℝ => g ‖β‖) := by
    funext β
    simp [g, Set.indicator, Metric.mem_closedBall, dist_zero_right]
  have hw : (fun r : ℝ => r ^ (Fintype.card J - 1) • g r) =
      (Ioi R).indicator (fun r : ℝ => r^q) := by
    funext r
    by_cases hr : r ∈ Ioi R
    · have hr' : 0 < r := hR.trans hr
      unfold g q
      rw [indicator_of_mem hr,indicator_of_mem hr,smul_eq_mul,← Real.rpow_natCast,
        ← Real.rpow_add hr', Nat.cast_sub (Fintype.card_pos : 0 < Fintype.card J),
        Nat.cast_one, sub_eq_add_neg _ κ]
    · simp [g,indicator_of_notMem hr]
  have hm : MeasurableSet (closedBall (0 : J → ℝ) R)ᶜ := measurableSet_closedBall.compl
  constructor
  · rw [← integrable_indicator_iff hm,hg,integrable_fun_norm_addHaar volume (f := g),
      Module.finrank_pi,hw]
    exact ((integrable_indicator_iff measurableSet_Ioi).mpr
      (integrableOn_Ioi_rpow_of_lt hq hR)).integrableOn
  · rw [← integral_indicator hm,hg,integral_fun_norm_addHaar volume g,Module.finrank_pi,hw,
      setIntegral_indicator measurableSet_Ioi,Set.inter_eq_right.mpr (Ioi_subset_Ioi hR.le),
      integral_Ioi_rpow_of_lt hq hR, nsmul_eq_mul, smul_eq_mul]
    rw [show q + 1 = (Fintype.card J : ℝ) - κ by unfold q; ring]
    unfold factor
    rw [show (κ - (Fintype.card J : ℝ)) = -((Fintype.card J : ℝ) - κ) by ring, div_neg]
    ring

theorem tail [Nonempty J] (b : ℝ) (t : ℕ) {κ C : ℝ}
    (hk : (Fintype.card J : ℝ) < κ) {f : (J → ℝ) → ℂ} (hf : Continuous f)
    (hd : ∀ β, exp (b*t) < ‖β‖ → ‖f β‖ ≤ C * ‖β‖^(-κ)) :
    Integrable f ∧ ‖(∫ β in box J b t, f β) - (∫ β, f β)‖ ≤
      C * factor J κ * exp ((b*((Fintype.card J : ℝ)-κ))*t) := by
  rw [box_eq]
  let U := closedBall (0 : J → ℝ) (exp (b*t))
  have hm : MeasurableSet U := measurableSet_closedBall
  obtain ⟨hi,he⟩ := radial J (exp_pos (b*t)) hk
  have hle : ∀ β ∈ Uᶜ, ‖f β‖ ≤ C * ‖β‖^(-κ) := by
    intro β hβ
    exact hd β (by simpa [U,Metric.mem_closedBall,dist_zero_right] using hβ)
  have ht : IntegrableOn f Uᶜ := by
    refine (hi.const_mul C).mono' hf.aestronglyMeasurable ?_
    exact (ae_restrict_iff' hm.compl).mpr (Eventually.of_forall hle)
  have hu : Integrable f := by
    have hb : IntegrableOn f U := hf.continuousOn.integrableOn_compact (isCompact_closedBall _ _)
    simpa using hb.union ht
  refine ⟨hu,?_⟩
  rw [norm_sub_rev, ← setIntegral_compl hm hu]
  refine (norm_integral_le_integral_norm _).trans
    ((setIntegral_mono_on ht.norm (hi.const_mul C) hm.compl hle).trans_eq ?_)
  rw [integral_const_mul, he, ← Real.exp_mul, ← mul_assoc, mul_right_comm b]

end Radial

variable {F : Type} [Field F] [NumberField F] {C : Type*} [Fintype C]
    {P : Family (Axis F) C} {S : C → Finset (𝓞 F)}
    {k l m : ℕ} {T : Finset C} {L X : ℝ} {d : Coeff F}

theorem mean_norm (H : ℝ) (s : ℕ) (a : 𝓞 F) (x : Test F P k T L) (β : Axis F → ℝ) :
    ‖mean H s a x β‖ ≤ 1 := by
  refine BlockIntegral.integral_le_one P x.i x.j _ ?_
  intro y hy
  rw [norm_mul,DisplacedPhase.norm_phase,mul_one]
  exact x.norm _ hy

/-- The displacement phase is continuous. The compact supports suffice
for the measurability of the other factor of the integrand. -/
theorem mean_cont (H : ℝ) (s : ℕ) (a : 𝓞 F) (x : Test F P k T L) :
    Continuous (mean H s a x) := by
  let μ := fun r => P.μ (BlockIntegral.label x.i x.j r)
  let K := fun r => P.Z (BlockIntegral.label x.i x.j r)
  letI hμ (r) : IsProbabilityMeasure (μ r) := P.prob _
  have hs : ∀ᵐ y ∂Measure.pi μ, ∀ r, y r ∈ K r := by
    rw [ae_all_iff]
    exact fun r => (Measure.quasiMeasurePreserving_eval μ r).ae
      (GridIntegral.ae_support P (BlockIntegral.label x.i x.j r))
  have hc : IsCompact (Set.univ.pi K) := isCompact_univ_pi (fun _ => P.compact _)
  have hz : Integrable x.Z (Measure.pi μ) := by
    have hl : LipschitzOnWith (Real.toNNReal L) x.Z (Set.univ.pi K) := by
      refine LipschitzOnWith.of_dist_le_mul fun y hy z hzz => ?_
      rw [dist_eq_norm]
      exact (x.lip y (Set.mem_univ_pi.mp hy) z (Set.mem_univ_pi.mp hzz)).trans
        (mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal L) dist_nonneg)
    have ho : IntegrableOn x.Z (Set.univ.pi K) (Measure.pi μ) :=
      hl.continuousOn.integrableOn_compact hc
    refine (ho.integrable_indicator hc.measurableSet).congr ?_
    filter_upwards [hs] with y hy
    exact Set.indicator_of_mem (Set.mem_univ_pi.mpr hy) _
  let A := RealShift.coeff H s a
  let f := fun (β : Axis F → ℝ) (y : Option (Fin k) → Axis F → ℝ) =>
    x.Z y * DisplacedPhase.phase (RealShift.dual F β) (A * ∏ j, TileApprox.chart F (y j))
  refine continuous_of_dominated (F := f) (μ := Measure.pi μ) ?_ ?_ (integrable_const 1) ?_
  · intro β
    have hp : Continuous (fun y : Option (Fin k) → Axis F → ℝ =>
        DisplacedPhase.phase (RealShift.dual F β) (A * ∏ j, TileApprox.chart F (y j))) := by
      unfold DisplacedPhase.phase
      fun_prop
    exact hz.aestronglyMeasurable.mul hp.aestronglyMeasurable
  · intro β
    filter_upwards [hs] with y hy
    unfold f
    rw [norm_mul,DisplacedPhase.norm_phase,mul_one]
    exact x.norm _ hy
  · exact ae_of_all _ fun y => continuous_const.mul
      (PhaseCurve.phase_continuous (RealShift.dual F).continuous _)

theorem target_cont (H : ℝ) (e : Choice d S X)
    (x : Test F P k (e.B ∪ e.D) L) (y : Test F P l (e.A ∪ e.D) L)
    (z : Test F P m (e.A ∪ e.B) L) : Continuous (target H e x y z) :=
  (((mean_cont H _ _ x).mul (mean_cont H _ _ y)).mul (mean_cont H _ _ z)).mul continuous_const

theorem cost {K A p b d κ : ℝ} (hgap : p+A < b*(κ-d)) :
    ∀ᶠ t : ℕ in atTop, K * exp (A*t) * exp ((b*(d-κ))*t) ≤ exp (-p*t) := by
  let δ := b*(κ-d)-(p+A)
  have hp : 0 < δ := sub_pos.mpr hgap
  filter_upwards [(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually
    (eventually_ge_atTop (K/δ))] with t ht
  have he : K ≤ exp (δ*t) := by
    have ht' := (div_le_iff₀ hp).mp ht
    linarith [add_one_le_exp (δ*t)]
  refine (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right he (exp_pos _).le) (exp_pos _).le).trans_eq ?_
  rw [← exp_add, ← exp_add]
  congr 1
  unfold δ
  ring

/-- Exponentially small error in extending the main term from the
displacement box to all frequencies. Only the first mean requires decay. -/
theorem uniform (F : Type) [Field F] [NumberField F] (P : Family (Axis F) C)
    (d : Coeff F) {κ M A b p : ℝ} (hk : (Fintype.card (Axis F) : ℝ) < κ)
    (hgap : p + A < b*(κ - Fintype.card (Axis F))) (hM : 0 ≤ M) :
    ∀ᶠ t : ℕ in atTop, ∀ {S : C → Finset (𝓞 F)} {X : ℝ} {k l m : ℕ} {L : ℝ}
      (e : Choice d S X) (x : Test F P k (e.B ∪ e.D) L)
      (y : Test F P l (e.A ∪ e.D) L) (z : Test F P m (e.A ∪ e.B) L),
      (∀ β : Axis F → ℝ, exp (b*t) < ‖β‖ →
        ‖mean (height t) e.A.card (freeze d.a e.A e.u) x β‖ ≤
          M * exp (A*t) * ‖β‖^(-κ)) →
      Integrable (target (height t) e x y z) ∧
      ‖(∫ β in box (Axis F) b t, target (height t) e x y z β) -
        (∫ β, target (height t) e x y z β)‖ ≤ exp (-p*t) := by
  filter_upwards [cost (K := ‖series d‖ * M * factor (Axis F) κ) hgap]
    with t ht S X k l m L e x y z hd
  obtain ⟨hi,hb⟩ := tail (Axis F) b t (C := ‖series d‖ * M * exp (A*t)) hk
    (target_cont (height t) e x y z) (by
      intro β hβ
      simp only [target, norm_mul]
      have h1 := mean_norm (height t) e.B.card (freeze d.b e.B e.u) y β
      have h2 := mean_norm (height t) e.D.card (freeze d.c e.D e.u) z β
      have h3 := mul_le_mul (hd β hβ) h1 (norm_nonneg _) (by positivity)
      have h4 := mul_le_mul h3 h2 (norm_nonneg _) (by positivity)
      exact (mul_le_mul_of_nonneg_right h4 (norm_nonneg (series d))).trans_eq (by ring))
  refine ⟨hi,hb.trans ?_⟩
  convert ht using 1
  ring

end TargetIntegral
#print axioms TargetIntegral.box_eq
#print axioms TargetIntegral.radial
#print axioms TargetIntegral.tail
#print axioms TargetIntegral.mean_norm
#print axioms TargetIntegral.mean_cont
#print axioms TargetIntegral.target_cont
#print axioms TargetIntegral.cost
#print axioms TargetIntegral.uniform
