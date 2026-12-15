import PairedPrescriptionTogether

/-!
# Uniform tests on the actual mixed embedding

Transport the elementary weak convergence by the integral basis map.
One fixed loss in the test norm is absorbed by exp(t), hence the
exponent in the error term is unchanged.
-/
noncomputable section
open Finset NumberField WeightFive.FourierCount Filter MeasureTheory Real
open NumberField.mixedEmbedding (mixedSpace)
open GlobalSieve MainData TileScales PairTransfer
open PairedPrescription (slotBudget)
open PairedCount (mixed)
open PairedDensity (kappa)
open scoped Classical Topology
namespace DirectLabels.Groups
set_option maxHeartbeats 3600000
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 780

variable {C : Type} [Fintype C] {F : Type} [Field F] [NumberField F]
    (P : Family (Axis F) C) {U : ℕ → C → Finset (𝓞 F)} {u : ℕ → C → 𝓞 F → ℝ}

def mixedBox : Set (C → mixedSpace F) :=
  Set.univ.pi fun i => TileApprox.chart F '' P.Z i

def unitTest (f : (C → mixedSpace F) → ℝ) : Prop :=
  (∀ x ∈ mixedBox P, |f x| ≤ 1) ∧
    ∀ x ∈ mixedBox P, ∀ y ∈ mixedBox P, |f x - f y| ≤ dist x y

theorem unitTest_pullback {f : (C → mixedSpace F) → ℝ} (hf : unitTest P f)
    {K : ℝ} (hK : max 1 (TileApprox.width F) ≤ K) :
    Test P (f ∘ mixed) K := by
  have hm (x : C → FreePairs.Vec F) (hx : ∀ i, x i ∈ P.Z i) : mixed x ∈ mixedBox P :=
    Set.mem_univ_pi.mpr fun i => ⟨_,hx i,rfl⟩
  refine ⟨fun x hx => (hf.1 _ (hm x hx)).trans ((le_max_left _ _).trans hK),?_⟩
  intro x hx y hy
  exact (hf.2 _ (hm x hx) _ (hm y hy)).trans ((PairedCount.mixed_dist x y).trans
    (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans hK) dist_nonneg))

omit [Fintype C] in
theorem mixed_scaled (S : C → Finset (𝓞 F)) (H : ℝ) (v : Row S) :
    mixed (scaled S H v) = fun i => H⁻¹ • mixedEmbedding F (algebraMap (𝓞 F) F (v i).val) :=
  funext fun i => TileApprox.chart_scaled F H (v i).val

def toMixed (μ : ProbabilityMeasure (FreePairs.Vec F)) : ProbabilityMeasure (mixedSpace F) :=
  μ.map (TileApprox.chart F).continuous.measurable.aemeasurable

theorem mixed_weak (hg : ArcLaws.System F P U u) (i : C) :
    Tendsto (fun t => toMixed (PairWeak.law (U t i) (u t i) (PairWeak.scale (height t))))
      atTop (𝓝 (toMixed (⟨P.μ i,P.prob i⟩ : ProbabilityMeasure (FreePairs.Vec F)))) :=
  ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _
    (PairWeak.elementary P hg i) (TileApprox.chart F).continuous

theorem equation_twenty_three (hu : ElementaryUniform P U u) (J : Finset (Coeff F))
    (r : ℕ) {b : ℝ} (hb : 0 ≤ b) :
    ∀ᶠ t : ℕ in atTop, ∀ d ∈ J, ∀ (G : Groups C r) (T : Finset C),
      slotBudget G.a G.b G.c T r → ∀ v : Row (U t),
      ∀ f : (C → mixedSpace F) → ℝ, unitTest P f →
      let p := restrictTo (U t) T
      let x := scaled (U t) (height t) v
      0 < mass p (prob (U t) (u t)) (p v) ∧
      Tendsto (G.physicalAverage P d T (f ∘ mixed) x) (𝓝[>] (0:ℝ))
        (𝓝 (G.physicalDensity P d T (f ∘ mixed) x)) ∧
      |mass p (G.signed (U t) (u t) (height t) d (f ∘ mixed)) (p v) /
        mass p (prob (U t) (u t)) (p v) -
        kappa d * G.physicalDensity P d T (f ∘ mixed) x| ≤ exp (-b*t) := by
  have he : Tendsto (fun t : ℕ => exp (t:ℝ)) atTop atTop :=
    tendsto_exp_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hu J r b 1 hb zero_le_one,
    he.eventually (eventually_ge_atTop (max 1 (TileApprox.width F)))] with t ht hc
  intro d hd G T hT v f hf
  obtain ⟨_,hm,ha⟩ := ht d hd G T hT (restrictTo (U t) T v)
  exact ⟨hm,(ha v rfl).2 _ (unitTest_pullback P hf (by rwa [one_mul]))⟩

end DirectLabels.Groups

#print axioms DirectLabels.Groups.unitTest_pullback
#print axioms DirectLabels.Groups.mixed_scaled
#print axioms DirectLabels.Groups.mixed_weak
#print axioms DirectLabels.Groups.equation_twenty_three
