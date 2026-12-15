import ShiftedMain

/-!
# Splitting off a free label

Split the product probability measure along the distinguished head variable.
The coupled test may be irregular away from its compact support. Its support
regularity gives a jointly measurable version of the head average and Fubini
applies at every fixed frequency.
-/

noncomputable section
open NumberField Finset MeasureTheory WeightFive.FourierCount
open scoped Classical
namespace HeadSplit
open MainData GlobalSieve
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 200000
variable {F : Type} [Field F] [NumberField F] {C : Type*} [Fintype C]
    {P : Family (Axis F) C} {k : ℕ} {T : Finset C} {L : ℝ}

def slice (H : ℝ) (s : ℕ) (a : 𝓞 F) (x : Test F P k T L)
    (β : Axis F → ℝ) (u : Fin k → Axis F → ℝ) :=
  ∫ v : Axis F → ℝ, x.Z (fun r => r.elim v u) *
    DisplacedPhase.phase (RealShift.dual F β)
      ((RealShift.coeff H s a * ∏ j, TileApprox.chart F (u j)) * TileApprox.chart F v)
    ∂P.μ x.i

private def pack (F : Type) [Field F] [NumberField F] (k : ℕ) :
    ((Fin k → Axis F → ℝ) × (Axis F → ℝ)) ≃ᵐ (Option (Fin k) → Axis F → ℝ) :=
  (MeasurableEquiv.piOptionEquivProd (fun _ : Option (Fin k) => Axis F → ℝ)).symm

private theorem pack_eq (u : Fin k → Axis F → ℝ) (v : Axis F → ℝ) :
    pack F k (u,v) = fun r => r.elim v u := by
  funext r
  cases r <;> rfl

private theorem pack_preserving (x : Test F P k T L) :
    MeasurePreserving (pack F k)
      ((Measure.pi fun j => P.μ (x.j j)).prod (P.μ x.i))
      (Measure.pi fun r => P.μ (BlockIntegral.label x.i x.j r)) := by
  letI hμ (i) : IsProbabilityMeasure (P.μ i) := P.prob _
  exact ⟨(pack F k).measurable,
    Measure.pi_map_piOptionEquivProd (β := fun _ : Option (Fin k) => Axis F → ℝ)
      (fun r => P.μ (BlockIntegral.label x.i x.j r))⟩

theorem test_integrable (x : Test F P k T L) :
    Integrable x.Z (Measure.pi fun r => P.μ (BlockIntegral.label x.i x.j r)) := by
  let μ := fun r => P.μ (BlockIntegral.label x.i x.j r)
  let K := fun r => P.Z (BlockIntegral.label x.i x.j r)
  letI hμ (r) : IsProbabilityMeasure (μ r) := P.prob _
  have hs : ∀ᵐ y ∂Measure.pi μ, ∀ r, y r ∈ K r := by
    rw [ae_all_iff]
    exact fun r => (Measure.quasiMeasurePreserving_eval μ r).ae
      (GridIntegral.ae_support P (BlockIntegral.label x.i x.j r))
  have hc : IsCompact (Set.univ.pi K) := isCompact_univ_pi (fun _ => P.compact _)
  have hl : LipschitzOnWith (Real.toNNReal L) x.Z (Set.univ.pi K) := by
    refine LipschitzOnWith.of_dist_le_mul fun y hy z hz => ?_
    rw [dist_eq_norm]
    exact (x.lip y (Set.mem_univ_pi.mp hy) z (Set.mem_univ_pi.mp hz)).trans
      (mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal L) dist_nonneg)
  have ho : IntegrableOn x.Z (Set.univ.pi K) (Measure.pi μ) :=
    hl.continuousOn.integrableOn_compact hc
  refine (ho.integrable_indicator hc.measurableSet).congr ?_
  filter_upwards [hs] with y hy
  exact Set.indicator_of_mem (Set.mem_univ_pi.mpr hy) _

private theorem test_prod (x : Test F P k T L) :
    Integrable (fun q : (Fin k → Axis F → ℝ) × (Axis F → ℝ) =>
      x.Z (fun r => r.elim q.2 q.1)) ((Measure.pi fun j => P.μ (x.j j)).prod (P.μ x.i)) := by
  have hz := (pack_preserving x).integrable_comp_of_integrable (test_integrable x)
  refine hz.congr (Filter.Eventually.of_forall ?_)
  rintro ⟨u,v⟩
  exact congrArg x.Z (pack_eq u v)

private def wave (H : ℝ) (s : ℕ) (a : 𝓞 F) (x : Test F P k T L)
    (β : Axis F → ℝ) (q : (Fin k → Axis F → ℝ) × (Axis F → ℝ)) :=
  x.Z (fun r => r.elim q.2 q.1) * DisplacedPhase.phase (RealShift.dual F β)
    ((RealShift.coeff H s a * ∏ j, TileApprox.chart F (q.1 j)) * TileApprox.chart F q.2)

private theorem wave_integrable (H : ℝ) (s : ℕ) (a : 𝓞 F) (x : Test F P k T L)
    (β : Axis F → ℝ) :
    Integrable (wave H s a x β) ((Measure.pi fun j => P.μ (x.j j)).prod (P.μ x.i)) := by
  have hφ : Continuous (fun q : (Fin k → Axis F → ℝ) × (Axis F → ℝ) =>
      DisplacedPhase.phase (RealShift.dual F β)
        ((RealShift.coeff H s a * ∏ j, TileApprox.chart F (q.1 j)) * TileApprox.chart F q.2)) := by
    unfold DisplacedPhase.phase
    fun_prop
  have hz := test_prod x
  refine hz.mono (hz.aestronglyMeasurable.mul hφ.aestronglyMeasurable)
    (Filter.Eventually.of_forall fun q => ?_)
  rw [wave, norm_mul, DisplacedPhase.norm_phase, mul_one]


theorem integrable (H : ℝ) (s : ℕ) (a : 𝓞 F) (x : Test F P k T L) (β : Axis F → ℝ) :
    Integrable (slice H s a x β) (Measure.pi fun j => P.μ (x.j j)) := by
  letI : IsProbabilityMeasure (P.μ x.i) := P.prob _
  exact (wave_integrable H s a x β).integral_prod_left

theorem split (H : ℝ) (s : ℕ) (a : 𝓞 F) (x : Test F P k T L) (β : Axis F → ℝ) :
    ShiftedMain.mean H s a x β = ∫ u, slice H s a x β u ∂Measure.pi (fun j => P.μ (x.j j)) := by
  letI hμ (i) : IsProbabilityMeasure (P.μ i) := P.prob _
  unfold ShiftedMain.mean
  rw [← (pack_preserving x).integral_comp']
  refine Eq.trans ?_ (integral_prod _ (wave_integrable H s a x β))
  apply integral_congr_ae
  refine Filter.Eventually.of_forall ?_
  rintro ⟨u,v⟩
  simp only [pack_eq, Fintype.prod_option, wave, Option.elim_none, Option.elim_some]
  rw [mul_comm (TileApprox.chart F v), mul_assoc]

theorem joint (H : ℝ) (s : ℕ) (a : 𝓞 F) (x : Test F P k T L) :
    AEStronglyMeasurable (fun w : (Axis F → ℝ) × (Fin k → Axis F → ℝ) =>
      slice H s a x w.1 w.2) (volume.prod (Measure.pi fun j => P.μ (x.j j))) := by
  letI hμ (i) : IsProbabilityMeasure (P.μ i) := P.prob _
  have hz := (test_prod x).aestronglyMeasurable.comp_snd (μ := (volume : Measure (Axis F → ℝ)))
  have ha := measurePreserving_prodAssoc (volume : Measure (Axis F → ℝ))
    (Measure.pi (fun j => P.μ (x.j j))) (P.μ x.i)
  have hφ : Continuous (fun q : ((Axis F → ℝ) × (Fin k → Axis F → ℝ)) × (Axis F → ℝ) =>
      DisplacedPhase.phase (RealShift.dual F q.1.1)
        ((RealShift.coeff H s a * ∏ j, TileApprox.chart F (q.1.2 j)) * TileApprox.chart F q.2)) := by
    unfold DisplacedPhase.phase
    fun_prop
  exact ((hz.comp_quasiMeasurePreserving ha.quasiMeasurePreserving).mul
    hφ.aestronglyMeasurable).integral_prod_right'

end HeadSplit
#print axioms HeadSplit.test_integrable
#print axioms HeadSplit.integrable
#print axioms HeadSplit.split
#print axioms HeadSplit.joint
