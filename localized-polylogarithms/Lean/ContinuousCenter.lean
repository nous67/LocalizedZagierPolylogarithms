import CenterMain

/-!
# Integration of continuously parametrized center sums

The label tuple is fixed as the displacement varies. In the sample
variables, boundedness and Lipschitz continuity are only required on
the compact supports. In the displacement variable each evaluation
is continuous, with no bound on a derivative in that variable.
-/
noncomputable section
open NumberField Finset Filter Real Module.Free MeasureTheory
open scoped Classical
namespace ContinuousCenter
open MainData GlobalSieve CenterFamily TileScales
set_option maxHeartbeats 1600000

structure Curve (F : Type) [Field F] [NumberField F] {C : Type*} [Fintype C]
    (P : Family (ChooseBasisIndex ℤ (𝓞 F)) C) (J : Type*) (k : ℕ) (T : Finset C) (L : ℝ) where
  i : C
  j : Fin k → C
  Z : (J → ℝ) → (Option (Fin k) → ChooseBasisIndex ℤ (𝓞 F) → ℝ) → ℂ
  count : T.card ≤ k
  head : i ∉ T
  tail : ∀ r, j r ∉ T
  norm : ∀ β y, (∀ r, y r ∈ P.Z (BlockIntegral.label i j r)) → ‖Z β y‖ ≤ 1
  lip : ∀ β y, (∀ r, y r ∈ P.Z (BlockIntegral.label i j r)) →
    ∀ z, (∀ r, z r ∈ P.Z (BlockIntegral.label i j r)) →
      ‖Z β y - Z β z‖ ≤ L * dist y z
  cont : ∀ y, Continuous (fun β => Z β y)

variable {F : Type} [Field F] [NumberField F] {C : Type*} [Fintype C]
  {P : Family (ChooseBasisIndex ℤ (𝓞 F)) C} {J : Type*} {k l m : ℕ}
  {T : Finset C} {L X : ℝ} {d : Coeff F}

def Curve.test (v : Curve F P J k T L) (β : J → ℝ) : Test F P k T L :=
  ⟨v.i,v.j,v.Z β,v.count,v.head,v.tail,v.norm β,v.lip β⟩

theorem average_cont [Fintype J] (v : Curve F P J k T L) :
    Continuous (fun β => average (v.test β)) := by
  let μ := fun r => P.μ (BlockIntegral.label v.i v.j r)
  let K := fun r => P.Z (BlockIntegral.label v.i v.j r)
  letI hμ (r) : IsProbabilityMeasure (μ r) := P.prob _
  have hs : ∀ᵐ y ∂Measure.pi μ, ∀ r, y r ∈ K r := by
    rw [ae_all_iff]
    exact fun r => (Measure.quasiMeasurePreserving_eval μ r).ae
      (GridIntegral.ae_support P (BlockIntegral.label v.i v.j r))
  have hc : IsCompact (Set.univ.pi K) := isCompact_univ_pi (fun _ => P.compact _)
  have hi (β) : Integrable (v.Z β) (Measure.pi μ) := by
    have hl : LipschitzOnWith (Real.toNNReal L) (v.Z β) (Set.univ.pi K) := by
      refine LipschitzOnWith.of_dist_le_mul fun y hy z hz => ?_
      rw [dist_eq_norm]
      exact (v.lip β y (Set.mem_univ_pi.mp hy) z (Set.mem_univ_pi.mp hz)).trans
        (mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal L) dist_nonneg)
    have ho : IntegrableOn (v.Z β) (Set.univ.pi K) (Measure.pi μ) :=
      hl.continuousOn.integrableOn_compact hc
    refine (ho.integrable_indicator hc.measurableSet).congr ?_
    filter_upwards [hs] with y hy
    exact Set.indicator_of_mem (Set.mem_univ_pi.mpr hy) _
  exact continuous_of_dominated (F := v.Z) (μ := Measure.pi μ)
    (fun β => (hi β).aestronglyMeasurable) (fun β => hs.mono (v.norm β))
    (integrable_const 1) (ae_of_all _ v.cont)

variable {S : C → Finset (𝓞 F)}

theorem wave_cont (v : Curve F P J k T L) (w : C → 𝓞 F → ℝ) (H : ℝ)
    (q : Ideal (𝓞 F)) (a : 𝓞 F) (χ : AddChar (𝓞 F ⧸ q) ℂ) :
    Continuous (fun β => ArcTest.wave (draw S H (v.test β)) w q a χ) := by
  simp only [draw, Curve.test, BlockIntegral.wave_eq]
  exact continuous_finset_sum _ fun _ _ => (continuous_const.mul (v.cont _)).mul continuous_const

theorem sum_cont (w : C → 𝓞 F → ℝ) (H : ℝ) (e : Choice d S X)
    (x : Curve F P J k (e.B ∪ e.D) L) (y : Curve F P J l (e.A ∪ e.D) L)
    (z : Curve F P J m (e.A ∪ e.B) L) :
    Continuous (fun β => sumAt w H e (x.test β) (y.test β) (z.test β)) := by
  unfold sumAt ArcCompare.block ArcCompare.value
  exact continuous_finset_sum _ fun q _ => continuous_finset_sum _ fun χ _ =>
    ((wave_cont x w H q _ χ).mul (wave_cont y w H q _ χ)).mul (wave_cont z w H q _ χ)

theorem integrated (F : Type) [Field F] [NumberField F] {C : Type*} [Fintype C]
    (P : Family (ChooseBasisIndex ℤ (𝓞 F)) C)
    {S : ℕ → C → Finset (𝓞 F)} {w : ℕ → C → 𝓞 F → ℝ}
    (h : CenterMain.Uniform F P S w) (J : Type*) [Fintype J]
    (d : Coeff F) (k l m : ℕ) {p b B : ℝ} (hp : 0 ≤ p) (hb : 0 ≤ b)
    (hB : 2*(p+(Fintype.card J : ℝ)*b+2) ≤ B) :
    ∀ᶠ t : ℕ in atTop, ∀ (e : Choice d (S t) (exp (B*t)))
      (x : Curve F P J k (e.B ∪ e.D) (exp ((B+1)*t)))
      (y : Curve F P J l (e.A ∪ e.D) (exp ((B+1)*t)))
      (z : Curve F P J m (e.A ∪ e.B) (exp ((B+1)*t))),
      let f := fun β => sumAt (w t) (height t) e (x.test β) (y.test β) (z.test β)
      let g := fun β => average (x.test β) * average (y.test β) * average (z.test β) * series d
      let U := CenterIntegral.box J b t
      (∫ β in U, ‖f β - g β‖) ≤ exp (-p*t) ∧
        ‖(∫ β in U, f β) - (∫ β in U, g β)‖ ≤ exp (-p*t) := by
  filter_upwards [CenterMain.integrated F P h J d k l m hp hb hB]
    with t ht e x y z f g U
  have hc : IsCompact U := isCompact_Icc
  have hf : Continuous f := sum_cont (w t) (height t) e x y z
  have hg : Continuous g :=
    (((average_cont x).mul (average_cont y)).mul (average_cont z)).mul continuous_const
  exact ht e x.test y.test z.test (hf.continuousOn.integrableOn_compact hc)
    (hg.continuousOn.integrableOn_compact hc)

end ContinuousCenter
#print axioms ContinuousCenter.average_cont
#print axioms ContinuousCenter.wave_cont
#print axioms ContinuousCenter.sum_cont
#print axioms ContinuousCenter.integrated
