import PairedCountLaws

/-!
# Product tests and the mixed-embedding metric

A product of two signed tests is admissible with a uniform bound.
Mixed-space Lipschitz estimates transport to integral coordinates
with one operator norm, regardless of the number of labels.
-/
noncomputable section
open NumberField WeightFive.FourierCount
open NumberField.mixedEmbedding (mixedSpace)
open scoped Classical
namespace PairedCount
open GlobalSieve PairCondition
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 180000

variable {F : Type} [Field F] [NumberField F] {C : Type*} {ι : Type}
    {P : Family (Axis F) C} {p : Frame ι C}
    {f g : (ι → FreePairs.Vec F) → ℝ} {M K : ℝ}

def mixed (x : ι → FreePairs.Vec F) : ι → mixedSpace F :=
  fun i => TileApprox.chart F (x i)

/-- Literal products in mixed-embedding space. -/
def mixedBlock (P : Family (Axis F) C) (p : Frame ι C) : Set (ι → mixedSpace F) :=
  {z | ∀ i, ∃ v ∈ P.Z (p.left i), ∃ w ∈ P.Z (p.right i),
    TileApprox.chart F v * TileApprox.chart F w = z i}

theorem mem_mixedBlock {x : ι → FreePairs.Vec F} :
    mixed x ∈ mixedBlock P p ↔ block P p x := by
  simp only [mixedBlock,Set.mem_setOf_eq,mixed,block,FreePairs.pair,
    ContinuousLinearEquiv.symm_apply_eq]

variable [Fintype ι]

theorem mixed_dist (x y : ι → FreePairs.Vec F) :
    dist (mixed x) (mixed y) ≤ ‖(TileApprox.chart F).toContinuousLinearMap‖ * dist x y := by
  refine (dist_pi_le_iff (mul_nonneg (norm_nonneg _) dist_nonneg)).mpr fun i => ?_
  have h := dist_le_pi_dist x y i
  rw [dist_eq_norm] at h
  rw [dist_eq_norm,mixed,mixed,← map_sub]
  exact ((TileApprox.chart F).toContinuousLinearMap.le_opNorm _).trans
    (mul_le_mul_of_nonneg_left h (norm_nonneg _))

namespace FullTest

theorem mono (hf : FullTest P p f M) (h : M ≤ K) : FullTest P p f K :=
  ⟨fun x hx => (hf.1 x hx).trans h,
    fun x hx y hy => (hf.2 x hx y hy).trans (mul_le_mul_of_nonneg_right h dist_nonneg)⟩

theorem mul (hf : FullTest P p f M) (hg : FullTest P p g M) (hM : 0 ≤ M) :
    FullTest P p (fun x => f x * g x) (2*M^2) := by
  constructor
  · intro x hx
    rw [abs_mul]
    exact (mul_le_mul (hf.1 x hx) (hg.1 x hx) (abs_nonneg _) hM).trans (by nlinarith)
  intro x hx y hy
  have hd := dist_nonneg (x := x) (y := y)
  calc
    _ = |(f x - f y) * g x + f y * (g x - g y)| := by ring_nf
    _ ≤ |f x - f y| * |g x| + |f y| * |g x - g y| := by
      rw [← abs_mul,← abs_mul]
      exact abs_add_le _ _
    _ ≤ (M * dist x y) * M + M * (M * dist x y) :=
      add_le_add (mul_le_mul (hf.2 x hx y hy) (hg.1 x hx) (abs_nonneg _) (mul_nonneg hM hd))
        (mul_le_mul (hf.1 y hy) (hg.2 x hx y hy) (abs_nonneg _) hM)
    _ = _ := by ring

theorem of_mixed {u : (ι → mixedSpace F) → ℝ} (hM : 0 ≤ M)
    (hb : ∀ x ∈ mixedBlock P p, |u x| ≤ M)
    (hl : ∀ x ∈ mixedBlock P p, ∀ y ∈ mixedBlock P p, |u x - u y| ≤ M * dist x y) :
    FullTest P p (fun x => u (mixed x)) (M * max 1 ‖(TileApprox.chart F).toContinuousLinearMap‖) := by
  constructor
  · intro x hx
    exact (hb _ (mem_mixedBlock.mpr hx)).trans (le_mul_of_one_le_right hM (le_max_left _ _))
  intro x hx y hy
  refine (hl _ (mem_mixedBlock.mpr hx) _ (mem_mixedBlock.mpr hy)).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left ((mixed_dist x y).trans
    (mul_le_mul_of_nonneg_right (le_max_right _ _) dist_nonneg)) hM

end FullTest
end PairedCount

#print axioms PairedCount.mem_mixedBlock
#print axioms PairedCount.mixed_dist
#print axioms PairedCount.FullTest.mono
#print axioms PairedCount.FullTest.mul
#print axioms PairedCount.FullTest.of_mixed
