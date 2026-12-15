import HeadTransform
import HeadSpectrum

/-!
# Fourier energy and decay in the original displacement coordinates

Pull the head transform back from the Euclidean space by its
volume-preserving coordinate identification. The sup norm in the
displacement box is dominated by the Euclidean norm, so this step
costs no additional constant in the decay estimate.
-/

noncomputable section
open NumberField MeasureTheory WeightFive.FourierCount
open scoped Classical FourierTransform InnerProductSpace
namespace SliceSpectrum
open GlobalSieve MainData

variable {F : Type} [Field F] [NumberField F] {C : Type*} [Fintype C]
    {P : Family (Axis F) C} {k : ℕ} {T : Finset C} {L K : ℝ}

theorem bound (H : ℝ) (s : ℕ) (a : 𝓞 F) (x : Test F P k T L)
    (u : Fin k → Axis F → ℝ) (B : EuclideanSpace ℝ (Axis F) ≃L[ℝ] EuclideanSpace ℝ (Axis F))
    (hB : ∀ β v : Axis F → ℝ, -⟪WithLp.toLp 2 v, B (WithLp.toLp 2 β)⟫_ℝ =
      RealShift.dual F β ((RealShift.coeff H s a * ∏ j, TileApprox.chart F (u j)) *
        TileApprox.chart F v))
    (hu : ∀ r, u r ∈ P.Z (x.j r)) (hL : 0 ≤ L)
    (hK : 1 ≤ K) (hb : ‖B.symm.toContinuousLinearMap‖ ≤ K)
    (hd : |B.toContinuousLinearMap.det|⁻¹ ≤ K) :
    let R := ((Fintype.card (Axis F):ℝ)+1)*P.R
    Integrable (fun β : Axis F → ℝ => ‖HeadSplit.slice H s a x β u‖^2) ∧
    (∫ β, ‖HeadSplit.slice H s a x β u‖^2) ≤
      K * (volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Axis F)) R) * P.B^2) ∧
    ∀ β, K ≤ ‖β‖ → ‖HeadSplit.slice H s a x β u‖ ≤
      K * volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Axis F)) (R+1)) *
        ((P.L:ℝ) + P.B*L) / ‖β‖ := by
  intro R
  have hC : 0 ≤ (P.L:ℝ) + P.B*L := add_nonneg (by positivity) (mul_nonneg P.hB hL)
  obtain ⟨hi,he,hdec⟩ := HeadSpectrum.bound B hK hb hd
    (HeadTransform.continuous x hu hL) (HeadTransform.support x u)
    (HeadTransform.norm x hu) hC (HeadTransform.lip x hu hL)
  simp_rw [HeadTransform.slice H s a x u B hB]
  refine ⟨(PiLp.volume_preserving_toLp (Axis F)).integrable_comp_of_integrable hi,?_,?_⟩
  · exact ((EuclideanSpace.volume_preserving_measurableEquiv (Axis F)).symm.integral_comp'
      (fun z => ‖𝓕 (HeadTransform.density x u) (B z)‖ ^ 2)).le.trans he
  · intro β hβ
    have hnorm : ‖β‖ ≤ ‖WithLp.toLp 2 β‖ := HeadTransform.norm_ofLp_le _
    have hp := zero_lt_one.trans_le hK
    exact (hdec _ (hβ.trans hnorm)).trans (div_le_div_of_nonneg_left
      (mul_nonneg (mul_nonneg hp.le measureReal_nonneg) hC) (hp.trans_le hβ) hnorm)

end SliceSpectrum
#print axioms SliceSpectrum.bound
