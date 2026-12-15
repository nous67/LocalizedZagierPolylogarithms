import GoncharovGrid
import ZagierComparison

/-!
# Simultaneous period restriction for a finite family of signed triples

The equation is aU + bV + cW = 0. The argument aU/((-c)W) is obtained
from the midpoint argument U/(2W) by multiplication by 2a/(-c).
On a shared family of boxes, positivity is assumed for each triple.
The arithmetic grid is shared, while each triple has its own solution set.
-/
noncomputable section
open Finset NumberField WeightFive.FourierCount MeasureTheory Filter
open GlobalSieve TileScales PeriodCriterion PairWeak
open DirectLabels DirectLabels.Groups
open scoped Classical
set_option maxHeartbeats 5400000
set_option synthInstance.maxHeartbeats 340000

namespace DirectLabels.Groups
variable {C : Type} [Fintype C] {r : ℕ} (G : Groups C r)
    {F : Type} [Field F] [NumberField F] (S : C → Finset (𝓞 F))
    (d : MainData.Coeff F)

def coeffArg (u : Row S) : F :=
  G.argument S u * (2 * (d.a : F) / -(d.c : F))

def coeffRatio (x : C → Axis F → ℝ) (v : InfinitePlace F) : ℂ :=
  G.ratio F x v * v.embedding (2 * (d.a : F) / -(d.c : F))

theorem coeffRatio_scaled (t : ℕ) (u : Row S) :
    G.coeffRatio d (scaled S (height t) u) = allEmbeddings F (G.coeffArg S d u) := by
  funext v
  rw [coeffRatio, G.ratio_scaled S t u v, allEmbeddings, coeffArg, map_mul]

theorem coeffRatio_lipschitz (P : Family (Axis F) C)
    (hP : ∀ j, ∀ y ∈ P.Z j, ∀ v, mixedEmbedding.normAtPlace v (TileApprox.chart F y) ≠ 0) :
    ∃ L, LipschitzOnWith L (G.coeffRatio d) (Set.univ.pi P.Z) := by
  apply lipschitz_of_smooth (isCompact_univ_pi P.compact)
  intro x hx
  have hs := G.smooth_ratio x fun j _ => hP j _ (Set.mem_univ_pi.mp hx j)
  exact contDiffAt_pi.mpr fun v => (contDiffAt_pi.mp hs v).mul contDiffAt_const

end DirectLabels.Groups

namespace GoncharovFamily
open ZagierComparison (G Labels Valid)

variable (F : Type) [Field F] [NumberField F] (i : ℕ) {η : ℝ} (hη : 0 < η)
    (P : Family (Axis F) (Labels i)) (S : Labels i → Finset (𝓞 F))
    (d : MainData.Coeff F)

def obs (x : Labels i → Axis F → ℝ) (j : PeriodCriterion.Index F i) :=
  archTest hη F i j ((G i).coeffRatio d x)

theorem regular
    (hP : ∀ j, ∀ y ∈ P.Z j, ∀ v, mixedEmbedding.normAtPlace v (TileApprox.chart F y) ≠ 0) :
    Regular P (obs F i hη d) := by
  obtain ⟨K,hK⟩ := (G i).coeffRatio_lipschitz d P hP
  intro j k
  obtain ⟨B,hB⟩ := product_pullback hη F i j k _ hK
  exact ⟨B,fun x hx => (hB x (Set.mem_univ_pi.mpr hx)).1,
    fun x hx y hy => (hB x (Set.mem_univ_pi.mpr hx)).2 y (Set.mem_univ_pi.mpr hy)⟩

def Near (η : ℝ) (u : Row S) : Prop :=
  (G i).solves S d u ∧ region F η ((G i).coeffArg S d u)

abbrev Solution (η : ℝ) := {u : Row S // Near F i S d η u}

def arg (η : ℝ) (x : Solution F i S d η) := (G i).coeffArg S d x.val

theorem realizes (t : ℕ) :
    Realizes S d (G i) t (obs F i hη d)
      (fun x : Solution F i S d η => x.val) (tests F i (arg F i S d η)) := by
  let χ := fun u => placeCutoff hη (allEmbeddings F ((G i).coeffArg S d u))
  refine ⟨χ,tests F i ((G i).coeffArg S d),?_,?_⟩
  · intro u hu hχ
    exact ⟨⟨u,hu,cutoff_region hη F hχ⟩,rfl,rfl⟩
  · intro u _ j
    rw [obs, (G i).coeffRatio_scaled S d t u]
    exact archTest_eq hη F i ((G i).coeffArg S d) u j

/-- Every sufficiently late grid in one sampling sequence is valid and
simultaneously restricts the period tests for all triples in the family. -/
theorem eventually_restriction [MeasurableSpace (𝓞 F)] [MeasurableSingletonClass (𝓞 F)]
    {K : Type*} [Finite K] (D : K → MainData.Coeff F)
    (hP : ∀ j, ∀ y ∈ P.Z j, ∀ v, mixedEmbedding.normAtPlace v (TileApprox.chart F y) ≠ 0)
    (hs : ∀ j, P.Z j ⊆ (P.μ j).support)
    (hp : ∀ k, Positive P (D k) (G i) (obs F i hη (D k))) :
    ∃ (U : ℕ → Labels i → Finset (𝓞 F)) (w : ℕ → Labels i → 𝓞 F → ℝ),
      ArcLaws.System F P U w ∧ ∀ᶠ t in atTop, Valid F i (U t) ∧ ∀ k,
        RestrictionRank.Restriction (SymbolRows.small (fun j => ↥(U t j)) (i+2))
          (fun x : Solution F i (U t) (D k) η => x.val) (tests F i (arg F i (U t) (D k) η)) := by
  obtain ⟨U,w,hg,hu⟩ := grid_family P (N := fun _ => i+2)
    (J := fun _ => PeriodCriterion.Index F i) D (fun _ => G i)
    (fun k => obs F i hη (D k)) hP hs (fun k => regular F i hη P (D k) hP) hp
  refine ⟨U,w,hg,?_⟩
  filter_upwards [hu,hg.sieve 0 0 le_rfl le_rfl] with t ht hd
  refine ⟨⟨?_,fun j x hx => (hd.1.valid j x hx).1,hd.1.separate⟩,?_⟩
  · intro j
    have hn := hd.1.total j
    by_contra he
    rw [not_nonempty_iff_eq_empty.mp he,sum_empty] at hn
    exact zero_ne_one hn
  · intro k
    obtain ⟨comp⟩ := ht k _ _ (realizes F i hη (U t) (D k) t)
    exact MarginalCriterion.restrict comp

/-- One finite arithmetic grid works for each individual equation. -/
theorem restriction {K : Type*} [Finite K] (D : K → MainData.Coeff F)
    (hP : ∀ j, ∀ y ∈ P.Z j, ∀ v, mixedEmbedding.normAtPlace v (TileApprox.chart F y) ≠ 0)
    (hs : ∀ j, P.Z j ⊆ (P.μ j).support)
    (hp : ∀ k, Positive P (D k) (G i) (obs F i hη (D k))) :
    ∃ S : Labels i → Finset (𝓞 F), Valid F i S ∧ ∀ k,
      RestrictionRank.Restriction (SymbolRows.small (fun j => ↥(S j)) (i+2))
        (fun x : Solution F i S (D k) η => x.val) (tests F i (arg F i S (D k) η)) := by
  letI : MeasurableSpace (𝓞 F) := ⊤
  letI : MeasurableSingletonClass (𝓞 F) := ⟨fun _ => trivial⟩
  obtain ⟨U,_,_,hu⟩ := eventually_restriction F i hη P D hP hs hp
  obtain ⟨t,ht⟩ := hu.exists
  exact ⟨U t,ht⟩

end GoncharovFamily
#print axioms DirectLabels.Groups.coeffRatio_scaled
#print axioms DirectLabels.Groups.coeffRatio_lipschitz
#print axioms GoncharovFamily.regular
#print axioms GoncharovFamily.realizes
#print axioms GoncharovFamily.eventually_restriction
#print axioms GoncharovFamily.restriction
