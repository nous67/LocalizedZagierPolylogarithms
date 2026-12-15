import GoncharovChange
import SliceTranslateSolution
import SliceMollifyActive

/-!
# The free and frozen logarithmic coordinates in the common scaled chart
-/
noncomputable section
open NumberField GlobalSieve WeightFive.FourierCount FiniteANOVA Metric
open MainData DirectLabels SliceMollify MeasureTheory
open DirectBox (Coord Vec coordOpen)
open scoped Classical Topology ContDiff
namespace GoncharovBox
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 280000
variable {F : Type} [Field F] [NumberField F] {k m N : ℕ}
    {P : Family (Axis F) (Fin m)} {G : Groups (Fin m) (4*N+2)}
    {e : Fin k ↪ Fin m} (R : ℝ) (hr : 0 < R)

def freeLog (z : FreeBox P e) := logAll F R hr (freeVal z)

def fullLog (P : Family (Axis F) (Fin m)) (e : Fin k ↪ Fin m)
    (u : FreeBox P e → ∀ i, ↥(P.Z i)) (z : FreeBox P e) :=
  logAll F R hr (fill P e u z)

theorem fullLog_free {u : FreeBox P e → ∀ i, ↥(P.Z i)}
    (hu : ∀ z i, u z (e i) = z i) (z : FreeBox P e) (i : Fin k) :
    fullLog R hr P e u z (e i) = freeLog R hr z i := by
  simp only [fullLog,logAll,fill,hu,freeLog,freeVal]

theorem fullLog_exp {R : ℝ} {hr : 0 < R} (hZ : P.Z = fun _ => box F R hr)
    (u : FreeBox P e → ∀ i, ↥(P.Z i)) (z : FreeBox P e) :
    expAll F R hr (fullLog R hr P e u z) = fill P e u z :=
  funext fun j => chart_logs F R hr ((congrFun hZ j) ▸ (u z j).property)

variable {J : Type} [Fintype J]

def SmoothSlice (P : Family (Axis F) (Fin m)) (d : Coeff F) (G : Groups (Fin m) (4*N+2))
    (e : Fin k ↪ Fin m) (u : FreeBox P e → ∀ i, ↥(P.Z i))
    (φ : (Fin m → Vec F) → J → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ε < 1/6 →
  ∀ (C : J → Type) [∀ j, Fintype (C j)] (s : ∀ j, C j → Finset (Fin m))
    (g : ∀ j i, (Active e (s j i) → Coord F) → ℝ),
    (∀ j i, fixedSet e ⊆ s j i) → (∀ j i, (s j i).card ≤ N) →
    (∀ j i, ContDiffOn ℝ ∞ (g j i) (ball 0 (1-ε))) →
    (∀ z, freeLog R hr z ∈ ball 0 (1-ε) →
      G.fullEquation d (fill P e u z) = 0 →
      (∑ j, φ (fill P e u z) j * ∑ i, g j i (fun l => freeLog R hr z l.val)) = 0) →
    ∀ z : FreeBox P e, freeLog R hr z ∈ ball 0 (1-ε) →
      ∀ j, (∑ i, g j i (fun l => freeLog R hr z l.val)) = 0

def SmoothSlices (P : Family (Axis F) (Fin m)) (d : Coeff F) (G : Groups (Fin m) (4*N+2))
    (φ : (Fin m → Vec F) → J → ℝ) : Prop :=
  ∀ {k : ℕ} (e : Fin k ↪ Fin m), (fixedSet e).card ≤ N →
    ∀ (u : FreeBox P e → ∀ i, ↥(P.Z i)), (∀ z i, u z (e i) = z i) →
    (∀ j ∈ fixedSet e, ∀ z y, u z j = u y j) → SmoothSlice R hr P d G e u φ

def LogSmall (P : Family (Axis F) (Fin m)) (e : Fin k ↪ Fin m)
    (ν : Measure (FreeBox P e)) (N : ℕ) (f : FreeBox P e → ℝ) : Prop :=
  ∃ (C : Type) (_ : Fintype C) (s : C → Finset (Fin m))
      (g : ∀ i, (Active e (s i) → Coord F) → ℝ),
    (∀ i, fixedSet e ⊆ s i) ∧ (∀ i, (s i).card ≤ N) ∧
    (∀ i, ∀ K ⊆ coordOpen F (Active e (s i)), IsCompact K → MemLp (g i) 2 (volume.restrict K)) ∧
    (∀ᵐ z ∂ν, f z = ∑ i, g i (fun j => freeLog R hr z j.val)) ∧
    (∀ᵐ z ∂FreeLaw P e, f z = ∑ i, g i (fun j => freeLog R hr z j.val))


end GoncharovBox
#print axioms GoncharovBox.fullLog_free
#print axioms GoncharovBox.fullLog_exp
