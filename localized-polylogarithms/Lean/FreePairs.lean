import JointCube
import DisplacedPhase
import FourierCount

/-!
# Free pairs in integral coordinates

Multiplication in the mixed embedding yields a pairing of the elementary
coordinates, with Lipschitz loss depending only on the chart and support
radius. Its value on two draws of scale H is their product at scale H².
The common bound is independent of the number of pairs and does not
require distinct slots.
-/
noncomputable section
open NumberField WeightFive.FourierCount JointCube
open scoped Classical
namespace FreePairs
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 200000

structure Slots (ι₁ ι₂ ι₃ : Type*) (k l m : ℕ) where
  a : ι₁ → Option (Fin k) × Option (Fin k)
  b : ι₂ → Option (Fin l) × Option (Fin l)
  c : ι₃ → Option (Fin m) × Option (Fin m)

variable (F : Type) [Field F] [NumberField F]

abbrev Vec := Axis F → ℝ
abbrev Input (k l m : ℕ) := Block (Axis F) k × Block (Axis F) l × Block (Axis F) m
abbrev Output (ι₁ ι₂ ι₃ : Type*) := (ι₁ → Vec F) × (ι₂ → Vec F) × (ι₃ → Vec F)

def pair (x y : Vec F) : Vec F :=
  (TileApprox.chart F).symm (TileApprox.chart F x * TileApprox.chart F y)

def cost (R : ℝ) : ℝ :=
  let W := ‖(TileApprox.chart F).toContinuousLinearMap‖
  max 1 (‖(TileApprox.chart F).symm.toContinuousLinearMap‖ * (W*(W*R) + (W*R)*W))

theorem cost_one (R : ℝ) : 1 ≤ cost F R := le_max_left _ _

theorem pair_scaled (H : ℝ) (x y : 𝓞 F) :
    pair F (AmbientTile.scaled (RingOfIntegers.basis F) H x)
        (AmbientTile.scaled (RingOfIntegers.basis F) H y) =
      AmbientTile.scaled (RingOfIntegers.basis F) (H^2) (x*y) := by
  apply (TileApprox.chart F).injective
  rw [pair,ContinuousLinearEquiv.apply_symm_apply,TileApprox.chart_scaled,
    TileApprox.chart_scaled,TileApprox.chart_scaled,map_mul,map_mul,smul_mul_assoc,
    mul_smul_comm,smul_smul,← inv_pow,pow_two]

theorem pair_lip {R D : ℝ} (hR : 0 ≤ R)
    {x y x' y' : Vec F} (hx : ‖x‖ ≤ R) (hy : ‖y'‖ ≤ R)
    (h₁ : dist x x' ≤ D) (h₂ : dist y y' ≤ D) :
    dist (pair F x y) (pair F x' y') ≤ cost F R * D := by
  let e := TileApprox.chart F
  let W := ‖e.toContinuousLinearMap‖
  let U := ‖e.symm.toContinuousLinearMap‖
  have hw : 0 ≤ W := norm_nonneg _
  have hu : 0 ≤ U := norm_nonneg _
  have hd := dist_nonneg.trans h₁
  have he {t : ℝ} {z : Vec F} (hz : ‖z‖ ≤ t) : ‖e z‖ ≤ W*t :=
    (e.toContinuousLinearMap.le_opNorm z).trans (mul_le_mul_of_nonneg_left hz hw)
  rw [dist_eq_norm] at h₁ h₂ ⊢
  change ‖e.symm (e x * e y) - e.symm (e x' * e y')‖ ≤ _
  rw [← map_sub]
  refine (e.symm.toContinuousLinearMap.le_opNorm _).trans ?_
  have hm : e x * e y - e x' * e y' = e (x-x') * e y' + e x * e (y-y') := by
    rw [map_sub,map_sub,sub_mul,mul_sub]; abel
  calc
    U * ‖e x * e y - e x' * e y'‖ ≤
        U * ((W*D)*(W*R) + (W*R)*(W*D)) := by
      rw [hm]
      apply mul_le_mul_of_nonneg_left _ hu
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · exact (DisplacedPhase.mixed_mul _ _).trans
          (mul_le_mul (he h₁) (he hy) (norm_nonneg _) (by positivity))
      · exact (DisplacedPhase.mixed_mul _ _).trans
          (mul_le_mul (he hx) (he h₂) (norm_nonneg _) (by positivity))
    _ = U * (W*(W*R) + (W*R)*W) * D := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) hd

variable {ι₁ ι₂ ι₃ : Type*} {k l m : ℕ} (s : Slots ι₁ ι₂ ι₃ k l m)

def group {ι : Type*} (a : ι → Option (Fin k) × Option (Fin k))
    (x : Block (Axis F) k) : ι → Vec F :=
  fun i => pair F (x (a i).1) (x (a i).2)

def project (q : Input F k l m) : Output F ι₁ ι₂ ι₃ :=
  (group F s.a q.1, group F s.b q.2.1, group F s.c q.2.2)

theorem scaled (H : ℝ) (X : Option (Fin k) → 𝓞 F)
    (Y : Option (Fin l) → 𝓞 F) (Z : Option (Fin m) → 𝓞 F) :
    project F s (fun j => AmbientTile.scaled (RingOfIntegers.basis F) H (X j),
        fun j => AmbientTile.scaled (RingOfIntegers.basis F) H (Y j),
        fun j => AmbientTile.scaled (RingOfIntegers.basis F) H (Z j)) =
      (fun i => AmbientTile.scaled (RingOfIntegers.basis F) (H^2) (X (s.a i).1 * X (s.a i).2),
       fun i => AmbientTile.scaled (RingOfIntegers.basis F) (H^2) (Y (s.b i).1 * Y (s.b i).2),
       fun i => AmbientTile.scaled (RingOfIntegers.basis F) (H^2) (Z (s.c i).1 * Z (s.c i).2)) := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> funext i <;> exact pair_scaled F H _ _

theorem group_lip {ι : Type*} [Fintype ι] (a : ι → Option (Fin k) × Option (Fin k))
    {R D : ℝ} (hR : 0 ≤ R) {x x' : Block (Axis F) k} (hx : ‖x‖ ≤ R) (hx' : ‖x'‖ ≤ R)
    (hd : dist x x' ≤ D) : dist (group F a x) (group F a x') ≤ cost F R * D := by
  have hd' := dist_nonneg.trans hd
  have hc := zero_le_one.trans (cost_one F R)
  refine (dist_pi_le_iff (mul_nonneg hc hd')).mpr fun i => ?_
  exact pair_lip F hR ((norm_le_pi_norm x (a i).1).trans hx)
    ((norm_le_pi_norm x' (a i).2).trans hx')
    ((dist_le_pi_dist x x' (a i).1).trans hd) ((dist_le_pi_dist x x' (a i).2).trans hd)

variable [Fintype ι₁] [Fintype ι₂] [Fintype ι₃]

theorem lip {R : ℝ} (hR : 0 ≤ R) {q q' : Input F k l m} (hq : ‖q‖ ≤ R) (hq' : ‖q'‖ ≤ R) :
    dist (project F s q) (project F s q') ≤ cost F R * dist q q' := by
  simp only [Prod.norm_def,max_le_iff] at hq hq'
  have hh : max (dist q.2.1 q'.2.1) (dist q.2.2 q'.2.2) ≤ dist q q' := le_max_right _ _
  exact max_le (group_lip F s.a hR hq.1 hq'.1 (le_max_left _ _))
    (max_le (group_lip F s.b hR hq.2.1 hq'.2.1 ((le_max_left _ _).trans hh))
      (group_lip F s.c hR hq.2.2 hq'.2.2 ((le_max_right _ _).trans hh)))

theorem compose {R : ℝ} (hR : 0 ≤ R) {S : Set (Input F k l m)} (hS : ∀ q ∈ S, ‖q‖ ≤ R)
    (φ : Output F ι₁ ι₂ ι₃ → ℝ)
    (hφ : ∀ a ∈ project F s '' S, |φ a| ≤ 1)
    (hLip : ∀ a ∈ project F s '' S, ∀ b ∈ project F s '' S, |φ a-φ b| ≤ dist a b) :
    (∀ q ∈ S, |φ (project F s q)| ≤ cost F R) ∧
    (∀ q ∈ S, ∀ q' ∈ S, |φ (project F s q)-φ (project F s q')| ≤ cost F R * dist q q') := by
  exact ⟨fun _ h => (hφ _ (Set.mem_image_of_mem _ h)).trans (cost_one F R),
    fun q h q' h' => (hLip _ (Set.mem_image_of_mem _ h) _ (Set.mem_image_of_mem _ h')).trans
      (lip F s hR (hS q h) (hS q' h'))⟩

end FreePairs
#print axioms FreePairs.cost_one
#print axioms FreePairs.pair_scaled
#print axioms FreePairs.pair_lip
#print axioms FreePairs.scaled
#print axioms FreePairs.group_lip
#print axioms FreePairs.lip
#print axioms FreePairs.compose
