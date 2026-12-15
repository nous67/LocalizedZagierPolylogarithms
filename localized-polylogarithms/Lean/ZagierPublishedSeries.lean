import ZagierPublishedTwist

/-!
# Formula (4.2) on the open disc and its continuation

Complex multiplication by a Bernoulli coefficient is performed
before projecting to ℝ(n−1). The continuous extension to the
twice-punctured plane satisfying (4.3) is unique. At the unit circle
the surviving top term is absolutely summable. We never identify
the unordered sum defining the order-one function on that circle
with a conditionally convergent ordered series.
-/
noncomputable section
open scoped Classical TensorProduct ComplexConjugate
open Module NumberField PeriodCriterion ZagierIntegral
namespace BBDR.Published
set_option maxHeartbeats 4700000
set_option synthInstance.maxHeartbeats 410000
set_option synthInstance.maxSize 950
set_option maxRecDepth 3900

open Filter
open scoped Topology

/-- Formula (4.2) with the terms grouped as in the publication. -/
def disc (n : ℕ) (z : ℂ) : ℂ :=
  projection n (∑ j ∈ Finset.range n, (bernoulli j : ℂ) / (j.factorial : ℂ) *
    (2 * (Real.log ‖z‖ : ℂ))^j * polylog (n-j) z)

theorem disc_eq (n : ℕ) (z : ℂ) : disc n z = writeAxis n (zagier n z) := by
  have h (j : ℕ) : (bernoulli j : ℂ) / (j.factorial : ℂ) *
      (2 * (Real.log ‖z‖ : ℂ))^j = (correction j z : ℂ) := by
    rw [correction_eq,mul_pow]
    push_cast
    ring
  simp only [disc,projection,LinearMap.comp_apply,readAxis_apply,h,zagier]

theorem continuous_writeAxis (n : ℕ) : Continuous (writeAxis n) := by
  by_cases h : Even n
  · simp only [show (writeAxis n : ℝ → ℂ) = fun x : ℝ => Complex.I * (x:ℂ) by
      funext x; simp [writeAxis_apply,h]]
    fun_prop
  · simp only [show (writeAxis n : ℝ → ℂ) = fun x : ℝ => (x:ℂ) by
      funext x; simp [writeAxis_apply,h]]
    fun_prop

/-- A continuous single-valued candidate with the two displayed
identities (4.2) and (4.3). No twist, conjugation or boundary
behavior beyond continuity is required. -/
structure Continuation (n : ℕ) where
  P : ℂ → ℂ
  cont : ContinuousOn P {z | z ≠ 0 ∧ z ≠ 1}
  formula : ∀ z, z ≠ 0 → ‖z‖ < 1 → P z = disc n z
  inversion : ∀ z, z ≠ 0 → z ≠ 1 → P z + (-1:ℂ)^n * P z⁻¹ = 0

theorem write_sign (m : ℕ) (x : ℝ) :
    writeAxis m ((-1:ℝ)^(m+1) * x) = -((-1:ℂ)^m * writeAxis m x) := by
  rw [← smul_eq_mul,map_smul,Complex.real_smul, Complex.ofReal_pow,
    Complex.ofReal_neg,Complex.ofReal_one,pow_succ]
  ring

/-- A witness using the convergent series and period inversion. -/
def canonical (n : ℕ) (hn : 1 < n) : Continuation n where
  P z := writeAxis n (globalPeriod n z)
  cont := (continuous_writeAxis n).comp_continuousOn (globalPeriod_continuous hn)
  formula z _ hz := by rw [disc_eq,globalPeriod_closed n hz.le]
  inversion z _ _ := by
    rw [globalPeriod_inversion n z,write_sign]
    exact neg_add_cancel _

variable {n : ℕ} (P : Continuation n)

theorem circle (hn : 1 < n) {z : ℂ} (hz : ‖z‖ = 1) (h1 : z ≠ 1) :
    P.P z = writeAxis n (globalPeriod n z) := by
  have ha : ∀ᶠ r : ℝ in 𝓝[<] 1, (r:ℂ) * z ≠ 0 ∧ ‖(r:ℂ) * z‖ < 1 := by
    have hp : ∀ᶠ r : ℝ in 𝓝[<] 1, 0 < r :=
      (eventually_gt_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds
    filter_upwards [hp,self_mem_nhdsWithin] with r hr hr'
    have hv : ‖(r:ℂ) * z‖ = r := by
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr,hz,mul_one]
    exact ⟨norm_pos_iff.mp (hv.symm ▸ hr : 0 < ‖(r:ℂ) * z‖),hv.trans_lt hr'⟩
  have ht : Tendsto (fun r : ℝ => (r:ℂ)*z) (𝓝[<] 1) (𝓝[{w | w ≠ 0 ∧ w ≠ 1}] z) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · have hc : Continuous (fun r : ℝ => (r:ℂ)*z) := by fun_prop
      simpa only [Complex.ofReal_one,one_mul] using
        ((hc.tendsto 1).mono_left (nhdsWithin_le_nhds (s := Set.Iio 1)))
    filter_upwards [ha] with r hr
    exact ⟨hr.1,fun h => hr.2.ne ((congrArg norm h).trans norm_one)⟩
  have h0 := norm_ne_zero_iff.mp (hz.trans_ne one_ne_zero)
  have hv := ((continuous_writeAxis n).tendsto _).comp (globalPeriod_radial hn hz h1)
  refine tendsto_nhds_unique ((P.cont z ⟨h0,h1⟩).tendsto.comp ht) (hv.congr' ?_)
  filter_upwards [ha] with r hr
  exact ((P.formula _ hr.1 hr.2).trans (disc_eq n _)).symm

theorem continuation_eq (hn : 1 < n) {z : ℂ} (h0 : z ≠ 0) (h1 : z ≠ 1) :
    P.P z = writeAxis n (globalPeriod n z) := by
  rcases lt_trichotomy ‖z‖ 1 with h|h|h
  · rw [P.formula z h0 h,disc_eq,globalPeriod_closed n h.le]
  · exact circle P hn h h1
  · have hi : ‖z⁻¹‖ < 1 := by rw [norm_inv]; exact inv_lt_one_of_one_lt₀ h
    rw [globalPeriod_inversion n z,write_sign,globalPeriod_closed n hi.le,
      ← disc_eq,← P.formula _ (inv_ne_zero h0) hi]
    exact eq_neg_of_add_eq_zero_left (P.inversion z h0 h1)

theorem circle_series (hn : 1 < n) {z : ℂ} (hz : ‖z‖ = 1) (h1 : z ≠ 1) :
    HasSum (fun j => projection n (term n z j)) (P.P z) := by
  rw [circle P hn hz h1]
  have h := globalPeriod_unit_series hn hz
  simpa only [projection,LinearMap.comp_apply,readAxis_apply,Function.comp_def] using
    h.map (writeAxis n).toAddMonoidHom (continuous_writeAxis n)

theorem continuation_onLine (hn : 1 < n) {z : ℂ} (h0 : z ≠ 0) (h1 : z ≠ 1) :
    OnLine n (P.P z) := by
  rw [continuation_eq P hn h0 h1]
  exact write_onLine n hn.le _

theorem continuation_conj (hn : 1 < n) {z : ℂ} (h0 : z ≠ 0) (h1 : z ≠ 1) :
    P.P (conj z) = conj (P.P z) := by
  rw [continuation_eq P hn (by simpa using h0 : conj z ≠ 0)
    (fun he => h1 ((starRingEnd ℂ).injective (he.trans (map_one (starRingEnd ℂ)).symm))),continuation_eq P hn h0 h1,globalPeriod_conj,conj_write]

end BBDR.Published
#print axioms BBDR.Published.disc_eq
#print axioms BBDR.Published.canonical
#print axioms BBDR.Published.circle
#print axioms BBDR.Published.circle_series
#print axioms BBDR.Published.continuation_eq
#print axioms BBDR.Published.continuation_onLine
#print axioms BBDR.Published.continuation_conj
