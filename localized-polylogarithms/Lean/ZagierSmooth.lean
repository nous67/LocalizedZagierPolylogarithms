import SliceTranslateSum
import FiniteANOVAInjective
import ZagierFormal

/-!
# The pointwise smooth question on the contracted boxes

Each coefficient is an arbitrary finite sum of smooth functions of small
sets of the free logarithmic coordinates. The tests depend only on the ratio.
-/
noncomputable section
open NumberField Finset Filter MeasureTheory WeightFive.FourierCount Metric
open GlobalSieve MainData DirectLabels DirectLabels.Groups DirectBox SliceShift SliceMollify
open scoped Classical Topology ContDiff
namespace FiniteANOVA
set_option maxHeartbeats 6400000
set_option synthInstance.maxHeartbeats 340000
set_option synthInstance.maxSize 580
set_option maxRecDepth 3700

variable {F : Type} [Field F] [NumberField F] {k m N : ℕ}
    {P : Family (Axis F) (Fin m)} {G : Groups (Fin m) (4*N+2)}
    {e : Fin k ↪ Fin m} {h : (fixedSet e).card < 4*N+2}
    {u : FreeBox P e → ∀ i, ↥(P.Z i)} {ν : Measure (FreeBox P e)}
    (sol : Solution P (Midpoint.coeff F) G e h u ν)
    (hu : ∀ z i, u z (e i) = z i) (hf : ∀ j ∈ fixedSet e, ∀ z y, u z j = u y j)
    (hZ : P.Z = fun _ => box F) (hp : ∀ i, ∀ x ∈ interior (P.Z i), 0 < P.ρ i x)
    (hs : ∀ i, P.Z i ⊆ (P.μ i).support)
    (μ : Measure ↥(shifts G (fixedSet e) (Coord F))) [μ.IsAddHaarMeasure]
    {J : Type} [Fintype J] (b : J → (InfinitePlace F → ℂ) → ℝ)
    {C : J → Type} [∀ j, Fintype (C j)] (s : ∀ j, C j → Finset (Fin m))
    (g : ∀ j i, (Active e (s j i) → Coord F) → ℝ)
    (hl : ∀ j i, fixedSet e ⊆ s j i) (hn : ∀ j i, (s j i).card ≤ N)
    (hg : ∀ j i, ∀ K ⊆ coordOpen F (Active e (s j i)), IsCompact K → MemLp (g j i) 2 (volume.restrict K))

def SmoothSlice (P : Family (Axis F) (Fin m)) (G : Groups (Fin m) (4*N+2))
    (e : Fin k ↪ Fin m) (u : FreeBox P e → ∀ i, ↥(P.Z i))
    (b : J → (InfinitePlace F → ℂ) → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ε < 1/6 →
  ∀ (C : J → Type) [∀ j, Fintype (C j)] (s : ∀ j, C j → Finset (Fin m))
    (g : ∀ j i, (Active e (s j i) → Coord F) → ℝ),
    (∀ j i, fixedSet e ⊆ s j i) → (∀ j i, (s j i).card ≤ N) →
    (∀ j i, ContDiffOn ℝ ∞ (g j i) (ball 0 (1-ε))) →
    (∀ z, freeLog z ∈ ball 0 (1-ε) →
      G.fullEquation (Midpoint.coeff F) (fill P e u z) = 0 →
      (∑ j, b j (G.ratio F (fill P e u z)) * ∑ i, g j i (fun l => freeLog z l.val)) = 0) →
    ∀ z : FreeBox P e, freeLog z ∈ ball 0 (1-ε) →
      ∀ j, (∑ i, g j i (fun l => freeLog z l.val)) = 0

def SmoothSlices (P : Family (Axis F) (Fin m)) (G : Groups (Fin m) (4*N+2))
    (b : J → (InfinitePlace F → ℂ) → ℝ) : Prop :=
  ∀ {k : ℕ} (e : Fin k ↪ Fin m), (fixedSet e).card ≤ N →
    ∀ (u : FreeBox P e → ∀ i, ↥(P.Z i)), (∀ z i, u z (e i) = z i) →
    (∀ j ∈ fixedSet e, ∀ z y, u z j = u y j) → SmoothSlice P G e u b

include sol hu hf hZ hp hs hl hn hg in
theorem Solution.zero_smooth (hc : ∀ j, Continuous (b j))
    (hinj : SmoothSlice P G e u b)
    (hq : ∀ᵐ z ∂ν, (∑ j, b j (G.ratio F (fill P e u z)) *
        ∑ i, g j i (fun l => freeLog z l.val)) = 0)
    {ε : ℝ} (hε : 0 < ε) (hsix : ε < 1/6) :
    ∀ z : FreeBox P e, freeLog z ∈ ball 0 (1-ε) → ∀ j,
      (∑ i, term e (s j i) G μ ε hε (g j i) (fun l => freeLog z l.val)) = 0 := by
  apply hinj ε hε hsix C s (fun j i => term e (s j i) G μ ε hε (g j i)) hl hn
  · exact fun j i => (smooth_term e (s j i) G μ (g := g j i) (hl j i) (hn j i) hε
      (by rw [← coord_ball F (Active e (s j i))]; exact hg j i)).1
  intro z hz he
  let t : (Σ j, C j) → Finset (Fin m) := fun a => s a.1 a.2
  let f : ∀ a : Σ j, C j, (Active e (t a) → Coord F) → ℝ := fun a => g a.1 a.2
  let r : (Σ j, C j) → (InfinitePlace F → ℂ) → ℝ := fun a => b a.1
  have H : ∀ᵐ y ∂ν, (∑ a, r a (G.ratio F (fill P e u y)) *
      f a (fun l => freeLog y l.val)) = 0 := by
    filter_upwards [hq] with y hy
    rw [Fintype.sum_sigma]
    simp only [Finset.mul_sum] at hy
    exact hy
  have heq := sol.smooth_ratio_sum hu hf hZ hp hs μ t f (fun a => hl a.1 a.2)
    (fun a => hn a.1 a.2) (fun a => hg a.1 a.2) hε r H hz he
    (fun a => (hc a.1).continuousAt)
  rw [Fintype.sum_sigma] at heq
  simp only [Finset.mul_sum]
  exact heq

end FiniteANOVA

namespace ZagierComparison
def SmoothIndependence (F : Type) [Field F] [NumberField F] (i : ℕ) {η : ℝ} (hη : 0 < η) :=
  FiniteANOVA.SmoothSlices (boxes F i) (G i) (PeriodCriterion.archTest hη F i)
end ZagierComparison

#print axioms FiniteANOVA.Solution.zero_smooth
