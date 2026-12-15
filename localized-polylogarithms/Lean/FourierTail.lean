import Mathlib

/-!
# Quantitative Fourier inversion

For a transform bounded by C times the negative k-th power of the norm
outside a ball, polar integration gives the exact integral of the majorant.
This proves integrability of the Fourier transform and yields an explicit
truncation error on any measurable frequency window containing the ball.
-/

noncomputable section
namespace FourierTail
open MeasureTheory Set Metric Module Real
open scoped FourierTransform RealInnerProductSpace

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ V] [Nontrivial V]

/-- Surface area factor divided by the excess decay exponent. -/
def factor (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ V] (k : ℝ) : ℝ :=
  (finrank ℝ V : ℝ) * volume.real (ball (0 : V) 1) / (k - finrank ℝ V)

/-- Exact radial tail with the Lebesgue measure induced by the inner product. -/
theorem radial (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ V] [Nontrivial V]
    {R k : ℝ} (hR : 0 < R) (hk : (finrank ℝ V : ℝ) < k) :
    IntegrableOn (fun w : V => ‖w‖ ^ (-k)) (closedBall (0 : V) R)ᶜ ∧
    (∫ w in (closedBall (0 : V) R)ᶜ, ‖w‖ ^ (-k)) =
       factor V k * R ^ ((finrank ℝ V : ℝ) - k) := by
  let p := (finrank ℝ V : ℝ) - 1 - k
  let g := (Ioi R).indicator (fun r : ℝ => r ^ (-k))
  have hp : p < -1 := by unfold p; linarith
  have hg : (closedBall (0 : V) R)ᶜ.indicator (fun w : V => ‖w‖ ^ (-k)) =
      (fun w : V => g ‖w‖) := by
    funext w
    simp [g, Set.indicator, Metric.mem_closedBall, dist_zero_right]
  have hw : (fun r : ℝ => r ^ (finrank ℝ V - 1) • g r) =
      (Ioi R).indicator (fun r : ℝ => r^p) := by
    funext r
    by_cases hr : r ∈ Ioi R
    · have hr' : 0 < r := hR.trans hr
      unfold g p
      rw [indicator_of_mem hr, indicator_of_mem hr, smul_eq_mul,
        ← Real.rpow_natCast, ← Real.rpow_add hr', Nat.cast_sub (Module.finrank_pos : 0 < finrank ℝ V),
        Nat.cast_one, sub_eq_add_neg _ k]
    · simp [g, indicator_of_notMem hr]
  have hm : MeasurableSet (closedBall (0 : V) R)ᶜ := measurableSet_closedBall.compl
  constructor
  · rw [← integrable_indicator_iff hm, hg, integrable_fun_norm_addHaar volume (f := g), hw]
    exact ((integrable_indicator_iff measurableSet_Ioi).mpr
      (integrableOn_Ioi_rpow_of_lt hp hR)).integrableOn
  · rw [← integral_indicator hm, hg, integral_fun_norm_addHaar volume g, hw,
      setIntegral_indicator measurableSet_Ioi, Set.inter_eq_right.mpr (Ioi_subset_Ioi hR.le),
      integral_Ioi_rpow_of_lt hp hR, nsmul_eq_mul, smul_eq_mul]
    rw [show p + 1 = (finrank ℝ V : ℝ) - k by unfold p; ring]
    unfold factor
    rw [show (k - (finrank ℝ V : ℝ)) = -((finrank ℝ V : ℝ) - k) by ring, div_neg]
    ring

variable {f : V → ℂ} {R k C : ℝ}

/-- Absolute convergence of the Fourier integral at infinity, plus the
quantitative L¹ tail. Decay is required only outside the chosen ball. -/
theorem transform_tail (hf : Integrable f) (hR : 0 < R)
    (hk : (finrank ℝ V : ℝ) < k)
    (hd : ∀ w : V, R < ‖w‖ → ‖𝓕 f w‖ ≤ C * ‖w‖ ^ (-k)) :
    Integrable (𝓕 f) ∧ (∫ w in (closedBall (0 : V) R)ᶜ, ‖𝓕 f w‖) ≤
      C * factor V k * R ^ ((finrank ℝ V : ℝ) - k) := by
  have hc : Continuous (𝓕 f) :=
    VectorFourier.fourierIntegral_continuous (L := innerₗ V)
      Real.continuous_fourierChar continuous_inner hf
  obtain ⟨hi,he⟩ := radial V hR hk
  have hm : MeasurableSet (closedBall (0 : V) R)ᶜ := measurableSet_closedBall.compl
  have hle : ∀ w ∈ (closedBall (0 : V) R)ᶜ, ‖𝓕 f w‖ ≤ C * ‖w‖ ^ (-k) := by
    intro w hw
    exact hd w (by simpa [Metric.mem_closedBall, dist_zero_right] using hw)
  have ht : IntegrableOn (𝓕 f) (closedBall (0 : V) R)ᶜ := by
    refine (hi.const_mul C).mono' hc.aestronglyMeasurable ?_
    exact (ae_restrict_iff' hm).mpr (Filter.Eventually.of_forall hle)
  constructor
  · have hb : IntegrableOn (𝓕 f) (closedBall (0 : V) R) :=
      hc.continuousOn.integrableOn_compact (isCompact_closedBall _ _)
    simpa using hb.union ht
  · refine (setIntegral_mono_on ht.norm (hi.const_mul C) hm hle).trans ?_
    rw [integral_const_mul, he, mul_assoc]

/-- Inversion on any measurable truncation containing the specified ball. -/
theorem inversion (hf : Integrable f) {v : V} (hv : ContinuousAt f v)
    (hR : 0 < R) (hk : (finrank ℝ V : ℝ) < k)
    (hd : ∀ w : V, R < ‖w‖ → ‖𝓕 f w‖ ≤ C * ‖w‖ ^ (-k))
    {s : Set V} (hs : MeasurableSet s) (hsub : closedBall (0 : V) R ⊆ s) :
    ‖f v - ∫ w in s, 𝐞 ⟪w,v⟫ • 𝓕 f w‖ ≤
      C * factor V k * R ^ ((finrank ℝ V : ℝ) - k) := by
  obtain ⟨hi,hbound⟩ := transform_tail hf hR hk hd
  have hphase : Integrable (fun w : V => 𝐞 ⟪w,v⟫ • 𝓕 f w) := by
    simpa using (Real.fourierIntegral_convergent_iff (-v)).mpr hi
  rw [← hf.fourier_inversion hi hv, Real.fourierIntegralInv_eq,
    ← setIntegral_compl hs hphase]
  refine (norm_integral_le_integral_norm _).trans ?_
  simp only [Circle.norm_smul]
  refine le_trans ?_ hbound
  exact setIntegral_mono_set hi.norm.integrableOn
    (Filter.Eventually.of_forall (fun w => norm_nonneg _))
    (Filter.Eventually.of_forall (fun _ x => Set.compl_subset_compl.mpr hsub x))


/-- In particular the phase at zero is one. -/
theorem at_zero (hf : Integrable f) (hv : ContinuousAt f 0)
    (hR : 0 < R) (hk : (finrank ℝ V : ℝ) < k)
    (hd : ∀ w : V, R < ‖w‖ → ‖𝓕 f w‖ ≤ C * ‖w‖ ^ (-k))
    {s : Set V} (hs : MeasurableSet s) (hsub : closedBall (0 : V) R ⊆ s) :
    ‖f 0 - ∫ w in s, 𝓕 f w‖ ≤
      C * factor V k * R ^ ((finrank ℝ V : ℝ) - k) := by
  simpa using inversion hf hv hR hk hd hs hsub

/-- A linear pairing changes the dual volume by the absolute determinant.
The frequency window may be a box in the pairing coordinates. -/
theorem paired (B : V ≃L[ℝ] V) (hf : Integrable f) (hv : ContinuousAt f 0)
    (hR : 0 < R) (hk : (finrank ℝ V : ℝ) < k)
    (hd : ∀ w : V, R < ‖w‖ → ‖𝓕 f w‖ ≤ C * ‖w‖ ^ (-k))
    {s : Set V} (hs : MeasurableSet s) (hsub : closedBall (0 : V) R ⊆ B '' s) :
    ‖f 0 - |B.toContinuousLinearMap.det| • (∫ w in s, 𝓕 f (B w))‖ ≤
      C * factor V k * R ^ ((finrank ℝ V : ℝ) - k) := by
  have hs' : MeasurableSet (B '' s) := B.toHomeomorph.measurableEmbedding.measurableSet_image' hs
  have ht := at_zero hf hv hR hk hd hs' hsub
  have hB : ∀ x ∈ s, HasFDerivWithinAt B B.toContinuousLinearMap s x :=
    fun x _ => B.toContinuousLinearMap.hasFDerivAt.hasFDerivWithinAt
  rw [integral_image_eq_integral_abs_det_fderiv_smul volume hs
    (f' := fun _ => B.toContinuousLinearMap) hB B.injective.injOn, integral_smul] at ht
  exact ht

/-- The power of L in the archimedean truncation step. -/
theorem scaled (B : V ≃L[ℝ] V) (hB : ∀ w, ‖w‖ ≤ ‖B w‖)
    (hf : Integrable f) (hv : ContinuousAt f 0)
    {L b A : ℝ} (hL : 0 < L) (hk : (finrank ℝ V : ℝ) < k)
    (hd : ∀ w : V, L ^ b < ‖w‖ → ‖𝓕 f w‖ ≤ C * L ^ A * ‖w‖ ^ (-k))
    {s : Set V} (hs : MeasurableSet s) (hsub : closedBall (0 : V) (L^b) ⊆ s) :
    ‖f 0 - |B.toContinuousLinearMap.det| • (∫ w in s, 𝓕 f (B w))‖ ≤
      C * factor V k * L ^ (A - b * (k - finrank ℝ V)) := by
  have hsub' : closedBall (0 : V) (L^b) ⊆ B '' s := by
    intro w hw
    refine ⟨B.symm w, hsub ?_, B.apply_symm_apply w⟩
    rw [mem_closedBall, dist_zero_right] at hw ⊢
    exact (hB (B.symm w)).trans (by simpa using hw)
  refine (paired B hf hv (Real.rpow_pos_of_pos hL b) hk hd hs hsub').trans_eq ?_
  rw [← Real.rpow_mul hL.le, show A - b * (k - (finrank ℝ V : ℝ)) =
    A + b * ((finrank ℝ V : ℝ) - k) by ring, Real.rpow_add hL]
  ring


section Trace
open scoped Classical
variable (ι κ : Type*) [Fintype ι] [Fintype κ]

/-- Real embeddings followed by real and imaginary parts of complex embeddings. -/
abbrev Coordinates (ι κ : Type*) [Fintype ι] [Fintype κ] :=
  EuclideanSpace ℝ (ι ⊕ κ ⊕ κ)

/-- Diagonal coefficients of minus the trace pairing. This sign converts
the positive exponential in the counting argument to Mathlib's forward
Fourier transform. -/
def traceWeights : ι ⊕ κ ⊕ κ → ℝ
  | .inl _ => -1
  | .inr (.inl _) => -2
  | .inr (.inr _) => 2

def traceMap : Coordinates ι κ →ₗ[ℝ] Coordinates ι κ :=
  Matrix.toEuclideanLin (Matrix.diagonal (traceWeights ι κ))

theorem trace_det : |LinearMap.det (traceMap ι κ)| = (4:ℝ) ^ Fintype.card κ := by
  rw [traceMap, Matrix.toEuclideanLin_eq_toLin, LinearMap.det_toLin, Matrix.det_diagonal,
    Fintype.prod_sum_type, Fintype.prod_sum_type]
  simp only [traceWeights, Finset.prod_const, Finset.card_univ, abs_mul, abs_pow, abs_neg,
    abs_one, one_pow, one_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)]
  rw [← mul_pow]
  norm_num

theorem trace_expands (w : Coordinates ι κ) : ‖w‖ ≤ ‖traceMap ι κ w‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun j _ => ?_)
  have hj : 1 ≤ ‖traceWeights ι κ j‖ := by
    rcases j with j|j|j <;> norm_num [traceWeights]
  have he : traceMap ι κ w j = traceWeights ι κ j * w j :=
    Matrix.mulVec_diagonal _ _ _
  rw [he, norm_mul]
  exact pow_le_pow_left₀ (norm_nonneg _) (le_mul_of_one_le_left (norm_nonneg _) hj) _


/-- Ordinary real multiplication at a real place and twice the real part
of the ordinary complex product at a complex place. -/
theorem trace_phase (x w : Coordinates ι κ) :
    -⟪x, traceMap ι κ w⟫ =
      (∑ i : ι, x (.inl i) * w (.inl i)) +
        ∑ j : κ, 2 * (x (.inr (.inl j)) * w (.inr (.inl j)) -
          x (.inr (.inr j)) * w (.inr (.inr j))) := by
  have he (j) : traceMap ι κ w j = traceWeights ι κ j * w j :=
    Matrix.mulVec_diagonal _ _ _
  have hr (a b : ℝ) : ⟪a,b⟫ = b * a := by simp
  rw [PiLp.inner_apply, Fintype.sum_sum_type, Fintype.sum_sum_type,
    neg_add, neg_add, ← Finset.sum_neg_distrib, ← Finset.sum_neg_distrib,
    ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
  congr 1
  · exact Finset.sum_congr rfl fun i _ => by rw [hr, he, traceWeights]; ring
  · exact Finset.sum_congr rfl fun j _ => by
      rw [hr, hr, he, he, traceWeights, traceWeights]; ring

variable {ι κ} [Nonempty (ι ⊕ κ ⊕ κ)]

/-- Truncated inversion for the real coordinate matrix of the trace
pairing. The factor 4 to the number of complex places converts ordinary
Lebesgue measure in the frequency coordinates to the dual measure. -/
theorem trace_scaled {f : Coordinates ι κ → ℂ} (hf : Integrable f)
    (hv : ContinuousAt f 0)
    {L b A : ℝ} (hL : 0 < L) (hk : (finrank ℝ (Coordinates ι κ) : ℝ) < k)
    (hd : ∀ w, L ^ b < ‖w‖ → ‖𝓕 f w‖ ≤ C * L ^ A * ‖w‖ ^ (-k))
    {s : Set (Coordinates ι κ)} (hs : MeasurableSet s)
    (hsub : closedBall (0 : Coordinates ι κ) (L^b) ⊆ s) :
    ‖f 0 - ((4:ℝ) ^ Fintype.card κ) • (∫ w in s, 𝓕 f (traceMap ι κ w))‖ ≤
      C * factor (Coordinates ι κ) k *
        L ^ (A - b * (k - finrank ℝ (Coordinates ι κ))) := by
  have hdet : LinearMap.det (traceMap ι κ) ≠ 0 := by
    rw [← abs_ne_zero, trace_det]
    positivity
  let B := (LinearMap.equivOfDetNeZero (traceMap ι κ) hdet).toContinuousLinearEquiv
  rw [← trace_det ι κ]
  exact scaled B (trace_expands ι κ) hf hv hL hk hd hs hsub


/-- Product of real intervals and complex discs, using squared radii. -/
def archBox (ι κ : Type*) [Fintype ι] [Fintype κ] (R : ℝ) : Set (Coordinates ι κ) :=
  (⋂ i : ι, {x | ‖x (.inl i)‖^2 ≤ R^2}) ∩
    (⋂ j : κ, {x | ‖x (.inr (.inl j))‖^2 + ‖x (.inr (.inr j))‖^2 ≤ R^2})

/-- The truncation in the counting argument with the actual archimedean window. -/
theorem trace_box {f : Coordinates ι κ → ℂ} (hf : Integrable f)
    (hv : ContinuousAt f 0)
    {L b A : ℝ} (hL : 0 < L) (hk : (finrank ℝ (Coordinates ι κ) : ℝ) < k)
    (hd : ∀ w, L ^ b < ‖w‖ → ‖𝓕 f w‖ ≤ C * L ^ A * ‖w‖ ^ (-k)) :
    ‖f 0 - ((4:ℝ) ^ Fintype.card κ) •
      (∫ w in archBox ι κ (L^b), 𝓕 f (traceMap ι κ w))‖ ≤
      C * factor (Coordinates ι κ) k *
        L ^ (A - b * (k - finrank ℝ (Coordinates ι κ))) := by
  apply trace_scaled hf hv hL hk hd
  · have hc (i : ι ⊕ κ ⊕ κ) : Continuous (fun x : Coordinates ι κ => ‖x i‖^2) :=
      (PiLp.continuous_apply 2 _ i).norm.pow 2
    exact (IsClosed.inter (isClosed_iInter fun i =>
      isClosed_le (hc (.inl i)) continuous_const) (isClosed_iInter fun j =>
        isClosed_le ((hc (.inr (.inl j))).add (hc (.inr (.inr j)))) continuous_const)).measurableSet
  · intro x hx
    rw [mem_closedBall, dist_zero_right] at hx
    have hbound := pow_le_pow_left₀ (norm_nonneg _) hx 2
    rw [EuclideanSpace.norm_sq_eq] at hbound
    refine ⟨mem_iInter.mpr fun i => ?_, mem_iInter.mpr fun j => ?_⟩
    · exact (Finset.single_le_sum (f := fun u => ‖x u‖^2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ (.inl i))).trans hbound
    · let t : Finset (ι ⊕ κ ⊕ κ) := {.inr (.inl j), .inr (.inr j)}
      have ht := (Finset.sum_le_sum_of_subset_of_nonneg (f := fun u => ‖x u‖^2)
        (Finset.subset_univ t) (fun _ _ _ => sq_nonneg _)).trans hbound
      simpa [t] using ht

end Trace

end FourierTail
#print axioms FourierTail.trace_box
#print axioms FourierTail.trace_phase
#print axioms FourierTail.trace_det
#print axioms FourierTail.trace_expands
#print axioms FourierTail.trace_scaled
#print axioms FourierTail.at_zero
#print axioms FourierTail.paired
#print axioms FourierTail.scaled
#print axioms FourierTail.radial
#print axioms FourierTail.transform_tail
#print axioms FourierTail.inversion

