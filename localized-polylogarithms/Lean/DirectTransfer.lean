import DirectCount
import FiniteANOVAModel

/-!
# From the direct count to the comparison used by the period criterion

The projection is the tuple with an empty slot at each free label.
At a solution the continuous observable is a common real cutoff times
the requested column of values. Squaring this cutoff in the equation
measure preserves the signed cross terms exactly.
-/

noncomputable section
open Finset NumberField WeightFive.FourierCount MeasureTheory Filter
open GlobalSieve MainData TileScales PairTransfer KernelAssembly FiniteANOVA
open scoped Classical
namespace DirectLabels.Groups
set_option maxHeartbeats 4400000
set_option synthInstance.maxHeartbeats 280000

variable {m N : ℕ} {J : Type} [Fintype J]
   {F : Type} [Field F] [NumberField F] (P : Family (Axis F) (Fin m))
   (S : Fin m → Finset (𝓞 F)) (w : Fin m → 𝓞 F → ℝ) (d : Coeff F)
   (G : Groups (Fin m) (4*N+2)) (t : ℕ)

abbrev Code := ∀ i, Option ↥(S i)

def mask (i j : FiniteANOVA.Index J m N) (v : Row S) : Code S :=
  fun k => if k ∈ i.2.val ∪ j.2.val then some (v k) else none

omit [NumberField F] [Fintype J] in
theorem freezes (i j : FiniteANOVA.Index J m N) :
    Freezes (mask S i j) (i.2.val ∪ j.2.val) := by
  intro u v
  constructor
  · intro h k hk
    simpa [mask,hk] using congrFun h k
  · intro h
    funext k
    by_cases hk : k ∈ i.2.val ∪ j.2.val
    · simp [mask,hk,h k hk]
    · simp [mask,hk]

variable (φ : (Fin m → Axis F → ℝ) → J → ℝ)

def pairTest (a b : J) (z : Fin m → Axis F → ℝ) := φ z a * φ z b

def target (i j : FiniteANOVA.Index J m N) :=
  G.main (i.2.val ∪ j.2.val) (by have := budget i j; omega)
    P S (height t) d (pairTest φ i.1 j.1)

def reference (i j : FiniteANOVA.Index J m N) : Code S → ℝ :=
  Function.extend (mask S i j) (target P S d G t φ i j) 0

variable [MeasurableSpace (𝓞 F)] [MeasurableSingletonClass (𝓞 F)]
    (μ : ∀ i, Measure ↥(P.Z i)) [∀ i, IsProbabilityMeasure (μ i)]
    (L : (∀ i, ↥(P.Z i)) → FiniteANOVA.Index J m N → FiniteANOVA.Index J m N → ℝ)
    (emb : ∀ i, ↥(S i) → ↥(P.Z i)) {ε : ℝ}

def weight (cut : Row S → ℝ) (u : Row S) : ℝ :=
  if G.solves S d u then
    (height t^(4*N+2))^Fintype.card (Axis F) * prob S w u * (cut u)^2
  else 0

variable {X : Type} (pr : X → Row S) (tests : X → J → ℝ)

structure Realizes : Prop where
  witness : ∃ (cut : Row S → ℝ) (feat : Row S → J → ℝ),
    (∀ u, G.solves S d u → cut u ≠ 0 → ∃ x, pr x = u ∧ feat u = tests x) ∧
    (∀ u, G.solves S d u → ∀ i, φ (scaled S (height t) u) i = cut u * feat u i)

theorem comparison
    (ht : Good P S w d t 1 1 (4*N+2))
    (hφ : ∀ i j, Test P (pairTest φ i j) (Real.exp (1*t)))
    (hε : Real.exp (-(1:ℝ)*t) ≤ ε)
    (prep : Prepared μ L emb (fun i (x : ↥(S i)) => w i x.val) ε)
    (stable : ∀ i j y, reference P S d G t φ i j (mask S i j y) = target P S d G t φ i j y)
    (sample : ∀ i j y, target P S d G t φ i j y = L (fun k => emb k (y k)) i j)
    (realizes : Realizes S d G t φ pr tests) :
    Nonempty (MarginalCriterion.Comparison (SymbolRows.small (fun i => ↥(S i)) N)
      pr tests (Supports (Fin m) N) (Code S) (Measure.pi μ)) := by
  obtain ⟨cut,feat,hs,hf⟩ := realizes.witness
  let W := weight S w d G t cut
  have supp : ∀ u, W u ≠ 0 → ∃ x, pr x = u ∧ feat u = tests x := by
    intro u hu
    by_cases he : G.solves S d u
    · exact hs u he (by intro h; simp [W,weight,h] at hu)
    · simp [W,weight,he] at hu
  let D := prep.data pr tests W feat supp (mask S) (freezes S) (reference P S d G t φ)
    (fun i j y => (stable i j y).trans (sample i j y))
  have hm : Match P S w d t 1 1 (μ := Measure.pi μ) (proj := pr) (tests := tests) (A := Code S) G D (pairTest φ) := by
    refine ⟨rfl,hε,freezes S,hφ,?_,stable⟩
    intro i j
    funext u
    change weight S w d G t cut u * (feat u i.1 * feat u j.1) =
      G.signed S w (height t) d (pairTest φ i.1 j.1) u
    by_cases he : G.solves S d u
    · simp only [weight,signed,if_pos he,pairTest,hf u he]
      ring
    · simp [weight,signed,he]
  exact ⟨D.assemble (hm.count ht)⟩

end DirectLabels.Groups
#print axioms DirectLabels.Groups.freezes
#print axioms DirectLabels.Groups.comparison
