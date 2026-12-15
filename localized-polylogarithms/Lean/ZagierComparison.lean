import DirectRestriction
import DirectBlocks
import DirectRatio
import PeriodRegularityPlaces
import FiniteANOVAFrozen

/-!
# From the explicit midpoint slice condition to period restriction

Write n = i+2. Every label is a single element of the ring of integers.
There are 4n+2 labels in each of three groups. The columns are all
solutions with period arguments in the indicated neighbourhood.
-/
noncomputable section
open Finset NumberField WeightFive.FourierCount MeasureTheory Filter
open GlobalSieve TileScales PeriodCriterion PairWeak
open DirectLabels DirectLabels.Groups
open scoped Classical
namespace ZagierComparison
set_option maxHeartbeats 5400000
set_option synthInstance.maxHeartbeats 340000

abbrev length (i : ℕ) := 4*(i+2)+2
abbrev Labels (i : ℕ) := Fin (3*length i)
abbrev G (i : ℕ) := blocks (length i)

variable (F : Type) [Field F] [NumberField F] (i : ℕ) {η : ℝ} (hη : 0 < η)
    (P : Family (Axis F) (Labels i))

def obs (x : Labels i → Axis F → ℝ) (j : PeriodCriterion.Index F i) :=
  archTest hη F i j ((G i).ratio F x)

def Slices : Prop :=
  FiniteANOVA.PositiveSlices (source P) (kernel P (Midpoint.coeff F) (G i) (obs F i hη))

theorem regular
    (hP : ∀ j, ∀ y ∈ P.Z j, ∀ v, mixedEmbedding.normAtPlace v (TileApprox.chart F y) ≠ 0) :
    Regular P (obs F i hη) := by
  obtain ⟨K,hK⟩ := (G i).ratio_lipschitz P hP
  intro j k
  obtain ⟨B,hB⟩ := product_pullback hη F i j k _ hK
  exact ⟨B,fun x hx => (hB x (Set.mem_univ_pi.mpr hx)).1,
    fun x hx y hy => (hB x (Set.mem_univ_pi.mpr hx)).2 y (Set.mem_univ_pi.mpr hy)⟩

variable (S : Labels i → Finset (𝓞 F))

def Near (η : ℝ) (u : Row S) : Prop :=
  (G i).solves S (Midpoint.coeff F) u ∧ region F η ((G i).argument S u)

abbrev Solution (η : ℝ) := {u : Row S // Near F i S η u}

def arg (η : ℝ) (x : Solution F i S η) := (G i).argument S x.val

theorem realizes (t : ℕ) :
    Realizes S (Midpoint.coeff F) (G i) t (obs F i hη)
      (fun x : Solution F i S η => x.val) (tests F i (arg F i S η)) := by
  let χ := fun u => placeCutoff hη (allEmbeddings F ((G i).argument S u))
  refine ⟨χ,tests F i ((G i).argument S),?_,?_⟩
  · intro u hu hχ
    exact ⟨⟨u,hu,cutoff_region hη F hχ⟩,rfl,rfl⟩
  · intro u _ j
    have he : (G i).ratio F (scaled S (height t) u) = allEmbeddings F ((G i).argument S u) :=
      funext ((G i).ratio_scaled S t u)
    unfold obs
    rw [he]
    exact archTest_eq hη F i ((G i).argument S) u j

def Valid : Prop :=
  (∀ j, (S j).Nonempty) ∧ (∀ j, ∀ x ∈ S j, x ≠ 0) ∧
    ∀ j k, j ≠ k → ∀ x ∈ S j, ∀ y ∈ S k, IsCoprime x y

variable [MeasurableSpace (𝓞 F)] [MeasurableSingletonClass (𝓞 F)]

abbrev Compared (η : ℝ) :=
  MarginalCriterion.Comparison (SymbolRows.small (fun j => ↥(S j)) (i+2))
    (fun x : Solution F i S η => x.val) (tests F i (arg F i S η))
    (FiniteANOVA.Supports (Labels i) (i+2)) (Code S) (Measure.pi (source P))

theorem comparison
    (hP : ∀ j, ∀ y ∈ P.Z j, ∀ v, mixedEmbedding.normAtPlace v (TileApprox.chart F y) ≠ 0)
    (hs : ∀ j, P.Z j ⊆ (P.μ j).support)
    (hp : Slices F i hη P) :
    ∃ S : Labels i → Finset (𝓞 F), Valid F i S ∧ Nonempty (Compared F i P S η) := by
  obtain ⟨U,w,hg,hu⟩ := from_positive P (Midpoint.coeff F) (G i) (obs F i hη)
    hP hs (regular F i hη P hP) (FiniteANOVA.PositiveSlices.frozen hp)
  obtain ⟨t,ht,hd⟩ := (hu.and (hg.sieve 0 0 le_rfl le_rfl)).exists
  refine ⟨U t,⟨?_,fun j x hx => (hd.1.valid j x hx).1, hd.1.separate⟩,
    ht _ _ (realizes F i hη (U t) t)⟩
  intro j
  have hn := hd.1.total j
  by_contra he
  rw [not_nonempty_iff_eq_empty.mp he,sum_empty] at hn
  exact zero_ne_one hn

omit [MeasurableSpace (𝓞 F)] [MeasurableSingletonClass (𝓞 F)] in
theorem restriction
    (hP : ∀ j, ∀ y ∈ P.Z j, ∀ v, mixedEmbedding.normAtPlace v (TileApprox.chart F y) ≠ 0)
    (hs : ∀ j, P.Z j ⊆ (P.μ j).support)
    (hp : Slices F i hη P) :
    ∃ S : Labels i → Finset (𝓞 F), Valid F i S ∧
      RestrictionRank.Restriction (SymbolRows.small (fun j => ↥(S j)) (i+2))
        (fun x : Solution F i S η => x.val) (tests F i (arg F i S η)) := by
  letI : MeasurableSpace (𝓞 F) := ⊤
  letI : MeasurableSingletonClass (𝓞 F) := ⟨fun _ => trivial⟩
  obtain ⟨U,hu,⟨comp⟩⟩ := comparison F i hη P hP hs hp
  exact ⟨U,hu,MarginalCriterion.restrict comp⟩

end ZagierComparison
#print axioms ZagierComparison.regular
#print axioms ZagierComparison.realizes
#print axioms ZagierComparison.comparison
#print axioms ZagierComparison.restriction
