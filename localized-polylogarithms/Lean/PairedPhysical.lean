import PairedCountLaws
import DeltaCount

/-!
# The signed equation in the original order of the three groups

Test the sum of three products against a shrinking set. The variables
retained in T are already continuous product labels. In particular
neither a choice of their two factors nor a height occurs in this law.
-/
noncomputable section
open NumberField Finset Filter MeasureTheory WeightFive.FourierCount Metric Real
open scoped Classical Topology
namespace PairedDensity
open GlobalSieve MainData TileScales PairCondition PairedCount HeadGeometry
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 340000
set_option synthInstance.maxSize 780
set_option maxRecDepth 3800
variable {F : Type} [Field F] [NumberField F] {C : Type*} {ι : Type}
    (P : Family (Axis F) C) (p : Frame ι C) [DecidableEq ι] [Fintype ι]
    {A B D T : Finset ι} {N R n : ℕ}

def total (d : Coeff F) (A B D : Finset ι) (z : ι → FreePairs.Vec F) : E F :=
  (coordinates F).symm
    (RealShift.embed d.a * ∏ i ∈ A, TileApprox.chart F (z i) +
     RealShift.embed d.b * ∏ i ∈ B, TileApprox.chart F (z i) +
     RealShift.embed d.c * ∏ i ∈ D, TileApprox.chart F (z i))

omit [DecidableEq ι] [Fintype ι] in
theorem total_rotate (d : Coeff F) (A B D : Finset ι) (z : ι → FreePairs.Vec F) :
    total (rotate d) B D A z = total d A B D z := by
  unfold total rotate
  congr 1
  dsimp
  ac_rfl

theorem series_rotate (d : Coeff F) : series (rotate d) = series d := by
  have he : LocalEuler.exceptional F (rotate d).ne = LocalEuler.exceptional F d.ne := by
    ext i
    rw [LocalEuler.mem_exceptional,LocalEuler.mem_exceptional]
    change d.b * d.c * d.a ∈ i.asIdeal ↔ _
    rw [mul_comm _ d.a,← mul_assoc]
  unfold series
  rw [he]

theorem cycle_integral {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace Z] (μ : Measure X) (ν : Measure Y) (ρ : Measure Z)
    [SFinite μ] [SFinite ν] [SFinite ρ] (f : Y × Z × X → ℂ) :
    ∫ y, f y ∂ν.prod (ρ.prod μ) =
    ∫ x, f (x.2.1,x.2.2,x.1) ∂μ.prod (ν.prod ρ) := by
  rw [← (measurePreserving_prodAssoc ν ρ μ).integral_comp']
  exact (Measure.measurePreserving_swap.integral_comp
    MeasurableEquiv.prodComm.measurableEmbedding _).symm

theorem glue_rotate {V : Type} (g : Groups A B D R) (T : Finset ι)
    (z : ι → V) (x : ↥(A \ T) → V) (y : ↥(B \ T) → V) (w : ↥(D \ T) → V) :
    glue z y w x = glue z x y w := by
  have h := (g.rotate.partition T).recover ((g.partition T).frozen z x y w)
  have hp := (g.partition T).parts z x y w
  simp only [Prod.mk.injEq] at hp
  rw [hp.1,hp.2.1,hp.2.2] at h
  exact h

def freeLaw (A B D T : Finset ι) :=
  DeltaCount.productLaw P (cut p (A \ T)) (cut p (B \ T)) (cut p (D \ T))

def average (d : Coeff F) (A B D T : Finset ι) (z : ι → FreePairs.Vec F)
    (ψ : (ι → FreePairs.Vec F) → ℝ) (r : ℝ) : ℝ :=
  ((volume.real (ball (0:E F) r))⁻¹ •
    (∫ x, if total d A B D (glue z x.1 x.2.1 x.2.2) ∈ ball 0 r
      then series d * (ψ (glue z x.1 x.2.1 x.2.2) : ℂ)
      else 0 ∂freeLaw P p A B D T)).re

theorem average_rotate (d : Coeff F) (g : Groups A B D R) (T : Finset ι)
    (z : ι → FreePairs.Vec F) (ψ : (ι → FreePairs.Vec F) → ℝ) :
    average P p (rotate d) B D A T z ψ = average P p d A B D T z ψ := by
  letI hl (i j : C) : IsProbabilityMeasure (JointDelta.law P i j) := JointDelta.prob P i j
  funext r
  unfold average freeLaw DeltaCount.productLaw DeltaCount.independent
  rw [cycle_integral]
  simp only [glue_rotate g T,total_rotate,series_rotate]

theorem average_congr (d : Coeff F) (g : Groups A B D R) {z z' : ι → FreePairs.Vec F}
    (he : ∀ i ∈ T, z i = z' i) (ψ : (ι → FreePairs.Vec F) → ℝ) :
    average P p d A B D T z ψ = average P p d A B D T z' ψ := by
  have hh (x : ↥(A \ T) → FreePairs.Vec F) (y : ↥(B \ T) → FreePairs.Vec F)
      (w : ↥(D \ T) → FreePairs.Vec F) : glue z x y w = glue z' x y w := by
    funext i
    unfold glue
    split_ifs with h₁ h₂ h₃
    · rfl
    · rfl
    · rfl
    · exact he i ((g.partition T).absent h₁ h₂ h₃)
  funext r
  unfold average
  simp only [hh]

end PairedDensity
#print axioms PairedDensity.total_rotate
#print axioms PairedDensity.series_rotate
#print axioms PairedDensity.cycle_integral
#print axioms PairedDensity.glue_rotate
#print axioms PairedDensity.average_rotate
#print axioms PairedDensity.average_congr
