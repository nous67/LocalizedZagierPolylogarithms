import DirectBoxCompletion
import DirectBoxFamily
import ZagierComparison

/-!
# Unconditional extension to a solution in the prescribed period window

For every number field and every window, one sequence of the actual
finite alphabets works simultaneously for all prescriptions on up to
the weight many labels. No coercivity or regulator assumption is used.
-/
noncomputable section
open NumberField Finset MeasureTheory Filter WeightFive.FourierCount
open NumberField.mixedEmbedding (mixedSpace normAtPlace)
open GlobalSieve TileScales DirectLabels DirectLabels.Groups PeriodCriterion
open scoped Classical Topology
namespace ZagierComparison
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 220000

variable (F : Type) [Field F] [NumberField F] (i : ℕ) {η : ℝ} (hη : 0 < η)

omit [NumberField F] in
theorem place_product {C : Type} (T : Finset C) (x : C → mixedSpace F)
    (v : InfinitePlace F) (hx : ∏ j ∈ T, x j = 1) :
    ∏ j ∈ T, placeValue F v (x j) = 1 := by
  unfold placeValue
  by_cases hv : v.IsReal
  · simp only [dif_pos hv,← Complex.ofReal_prod]
    have hh := congrArg (fun z : mixedSpace F => z.1 ⟨v,hv⟩) hx
    simp only [Prod.fst_prod,Finset.prod_apply,Prod.fst_one,Pi.one_apply] at hh
    rw [hh,Complex.ofReal_one]
  · simp only [dif_neg hv]
    have hh := congrArg (fun z : mixedSpace F =>
      z.2 ⟨v,InfinitePlace.not_isReal_iff_isComplex.mp hv⟩) hx
    simpa only [Prod.snd_prod,Finset.prod_apply,Prod.snd_one,Pi.one_apply] using hh

def windowTest := pairTest (obs F i hη) (.inl none) (.inl none)

theorem window_center (y : Labels i → Axis F → ℝ)
    (ha : (∏ j ∈ (G i).a, TileApprox.chart F (y j)) = 1)
    (hc : (∏ j ∈ (G i).c, TileApprox.chart F (y j)) = 1) :
    windowTest F i hη y = 1 := by
  have hcut : placeCutoff hη ((G i).ratio F y) = 1 := by
    apply placeCutoff_one
    intro v
    have h1 := place_product F _ (fun j => TileApprox.chart F (y j)) v ha
    have h2 := place_product F _ (fun j => TileApprox.chart F (y j)) v hc
    simp only [ratio,h1,h2,mul_one,sub_self,norm_zero]
    positivity
  simp [windowTest,pairTest,obs,archTest,archValue,hcut]

theorem window_nonzero (S : Labels i → Finset (𝓞 F)) (t : ℕ) (y : Row S)
    (h : windowTest F i hη (scaled S (height t) y) ≠ 0) :
    PeriodCriterion.region F η ((G i).argument S y) := by
  have he : (G i).ratio F (scaled S (height t) y) =
      allEmbeddings F ((G i).argument S y) := funext ((G i).ratio_scaled S t y)
  apply cutoff_region hη
  intro hz
  exact h (by simp [windowTest,pairTest,obs,archTest,he,hz])

def Extends (η : ℝ) (S : Labels i → Finset (𝓞 F)) : Prop :=
  ∀ T : Finset (Labels i), T.card ≤ i+2 → ∀ u : ∀ j : ↥T, ↥(S j.val),
    ∃ y : Solution F i S η, ∀ j : ↥T, y.val j.val = u j

include hη in
theorem near_completion :
    ∃ (S : ℕ → Labels i → Finset (𝓞 F)) (w : ℕ → Labels i → 𝓞 F → ℝ)
      (P : Family (Axis F) (Labels i)),
      P.Z = (fun _ => DirectBox.box F) ∧ ArcLaws.System F P S w ∧
      ∀ᶠ t in atTop, Valid F i (S t) ∧ Extends F i η (S t) := by
  obtain ⟨P,hZ,hs,hp,hu⟩ := DirectBox.family F (Labels i)
  obtain ⟨S,w,hg,ht⟩ := DirectLabels.Groups.laws P hu
  have hr := regular F i hη P hu
  have hw : ∀ᶠ t : ℕ in atTop, Test P (windowTest F i hη) (Real.exp (1*t)) :=
    (hr.eventually P _).mono fun _ h => h (.inl none) (.inl none)
  have he := (G i).completion P (windowTest F i hη) hs hp hZ
    (hr.continuous P _ (.inl none) (.inl none)) (fun _ => mul_self_nonneg _)
    (fun y ha _ hc => by rw [window_center _ _ _ y ha hc]; exact zero_lt_one)
    (ht (Midpoint.coeff F) (length i) 1 1 zero_le_one zero_le_one) hw
  refine ⟨S,w,P,hZ,hg,?_⟩
  filter_upwards [he,hg.sieve 0 0 le_rfl le_rfl] with t h hgood
  have hv (j) : (S t j).Nonempty := by
    have hh := hgood.1.total j
    by_contra hx
    rw [not_nonempty_iff_eq_empty.mp hx,sum_empty] at hh
    exact zero_ne_one hh
  refine ⟨⟨hv,fun j x hx => (hgood.1.valid j x hx).1,hgood.1.separate⟩,?_⟩
  intro T hT u
  let v : Row (S t) := fun j => if hj : j ∈ T then u ⟨j,hj⟩ else ⟨_,(hv j).choose_spec⟩
  obtain ⟨y,hy,hy',hne⟩ := h T hT v
  refine ⟨⟨y,hy',window_nonzero F i hη _ t y hne⟩,fun j => ?_⟩
  exact (hy j.val j.property).trans (dif_pos j.property)

end ZagierComparison
#print axioms ZagierComparison.window_center
#print axioms ZagierComparison.window_nonzero
#print axioms ZagierComparison.near_completion
