import JointPrecision
import PairedOne

/-!
# Representation of bounded Lipschitz data on the free support

Represent each joint observable on the compact cube while preserving the
values at all admissible tuples. The extension cost is independent of the
sets of prescribed values and of their probability.
-/
noncomputable section
open scoped Classical unitInterval
namespace JointPullback
open JointCube JointPrecision

abbrev Space (ι : Type) (k l m : ℕ) := Block ι k × Block ι l × Block ι m
variable {ι : Type} {k l m : ℕ}

section Support
open NumberField WeightFive.FourierCount PairedOne
variable {F : Type} [Field F] [NumberField F] {C : Type*}
  (P : GlobalSieve.Family (Axis F) C) (x : Labels C k) (y : Labels C l) (z : Labels C m)

def support : Set (Space (Axis F) k l m) :=
  {q | (∀ i, q.1 i ∈ P.Z (BlockIntegral.label x.head x.tail i)) ∧
    (∀ i, q.2.1 i ∈ P.Z (BlockIntegral.label y.head y.tail i)) ∧
    (∀ i, q.2.2 i ∈ P.Z (BlockIntegral.label z.head z.tail i))}

theorem support_bound : ∀ q ∈ support P x y z, ‖q‖ ≤ P.R := by
  intro q hq
  rw [Prod.norm_def,Prod.norm_def,max_le_iff,max_le_iff]
  exact ⟨(pi_norm_le_iff_of_nonneg P.hR).mpr fun i => P.bound _ _ (hq.1 i),
    (pi_norm_le_iff_of_nonneg P.hR).mpr fun i => P.bound _ _ (hq.2.1 i),
    (pi_norm_le_iff_of_nonneg P.hR).mpr fun i => P.bound _ _ (hq.2.2 i)⟩

end Support

def scalar (R : ℝ) (u : I) := (2*(u:ℝ)-1) * max 1 R

theorem scalar_coord {R u : ℝ} (h : |u| ≤ R) : scalar R (coord R u) = u := by
  have hq : 0 < max 1 R := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hl : |u / max 1 R| ≤ 1 := by
    rw [abs_div,abs_of_pos hq]
    exact (div_le_one hq).mpr (h.trans (le_max_right _ _))
  obtain ⟨hm,hp⟩ := abs_le.mp hl
  unfold scalar coord
  dsimp only
  rw [min_eq_right (by linarith), max_eq_right (by linarith)]
  field_simp
  ring

theorem scalar_distance (R : ℝ) (u v : I) :
    dist (scalar R u) (scalar R v) = 2 * max 1 R * dist u v := by
  have hq : 0 < max 1 R := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  rw [Real.dist_eq, Subtype.dist_eq, Real.dist_eq, scalar, scalar,
    ← sub_mul, sub_sub_sub_cancel_right, ← mul_sub, abs_mul, abs_mul, abs_of_pos hq,
    abs_of_pos (by norm_num : (0:ℝ)<2)]
  ring

def decode (R : ℝ) (v : Box ι k l m) : Space ι k l m :=
  (fun i j => scalar R (v (.inl (i,j))),
   fun i j => scalar R (v (.inr (.inl (i,j)))),
   fun i j => scalar R (v (.inr (.inr (i,j)))))

variable [Fintype ι]

theorem recover {R : ℝ} {q : Space ι k l m} (h : ‖q‖ ≤ R) :
    decode R (encode R q.1 q.2.1 q.2.2) = q := by
  rw [Prod.norm_def,Prod.norm_def, max_le_iff,max_le_iff] at h
  have aux {k : ℕ} (x : Block ι k) (hx : ‖x‖ ≤ R) (i : Option (Fin k)) (j : ι) :
      scalar R (coord R (x i j)) = x i j := by
    apply scalar_coord
    rw [←Real.norm_eq_abs]
    exact (norm_le_pi_norm (x i) j).trans ((norm_le_pi_norm x i).trans hx)
  exact Prod.ext (funext fun i => funext fun j => aux _ h.1 i j)
    (Prod.ext (funext fun i => funext fun j => aux _ h.2.1 i j)
        (funext fun i => funext fun j => aux _ h.2.2 i j))

theorem dist_decode (R : ℝ) (u v : Box ι k l m) :
    dist (decode R u) (decode R v) ≤ 2 * max 1 R * dist u v := by
  have hp : 0 ≤ 2 * max 1 R := by positivity
  have h := mul_nonneg hp (dist_nonneg (x := u) (y := v))
  have aux (i : Dim ι k l m) :
      dist (scalar R (u i)) (scalar R (v i)) ≤ 2 * max 1 R * dist u v :=
    (scalar_distance R _ _).trans_le (mul_le_mul_of_nonneg_left (dist_le_pi_dist u v i) hp)
  rw [Prod.dist_eq,Prod.dist_eq,max_le_iff,max_le_iff]
  exact ⟨(dist_pi_le_iff h).mpr fun i => (dist_pi_le_iff h).mpr fun j => aux (.inl (i,j)),
    (dist_pi_le_iff h).mpr fun i => (dist_pi_le_iff h).mpr fun j => aux (.inr (.inl (i,j))),
    (dist_pi_le_iff h).mpr fun i => (dist_pi_le_iff h).mpr fun j => aux (.inr (.inr (i,j)))⟩

theorem extend {R T : ℝ} (hT : 0 ≤ T) {S : Set (Space ι k l m)}
    (hr : ∀ q ∈ S, ‖q‖ ≤ R) (f : Space ι k l m → ℝ)
    (hf : ∀ q ∈ S, |f q| ≤ T)
    (hl : ∀ x ∈ S, ∀ y ∈ S, |f x - f y| ≤ T * dist x y) :
    ∃ g : C(Box ι k l m,ℝ), Admissible (2 * max 1 R * T) g ∧
      ∀ q ∈ S, g (encode R q.1 q.2.1 q.2.2) = f q := by
  let K := 2 * max 1 R * T
  have hk : T ≤ K := le_mul_of_one_le_left hT (by linarith [le_max_left (1:ℝ) R])
  have hk' := hT.trans hk
  have hs : LipschitzOnWith (Real.toNNReal K) (f ∘ decode R) (decode R ⁻¹' S) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro u hu v hv
    rw [Real.dist_eq,Real.coe_toNNReal _ hk']
    exact (hl _ hu _ hv).trans ((mul_le_mul_of_nonneg_left (dist_decode R u v) hT).trans_eq
      (by unfold K; ring))
  obtain ⟨g,hg,he⟩ := hs.extend_real
  refine ⟨⟨fun u => max (-T) (min T (g u)),continuous_const.max (continuous_const.min hg.continuous)⟩,
    ⟨?_,?_⟩,?_⟩
  · intro u
    exact (abs_le.mpr ⟨le_max_left _ _,max_le (neg_le_self hT) (min_le_left _ _)⟩).trans hk
  · intro u v
    change |max (-T) (min T (g u)) - max (-T) (min T (g v))| ≤ K * dist u v
    refine (abs_max_sub_max_le_max _ _ _ _).trans (max_le ?_ ?_)
    · simp only [sub_self, abs_zero]; exact mul_nonneg hk' dist_nonneg
    refine (abs_min_sub_min_le_max _ _ _ _).trans (max_le ?_ ?_)
    · simp only [sub_self, abs_zero]; exact mul_nonneg hk' dist_nonneg
    simpa only [Real.dist_eq,Real.coe_toNNReal _ hk'] using hg.dist_le_mul u v
  · intro q hq
    let u := encode R q.1 q.2.1 q.2.2
    have hq' : decode R u = q := recover (hr _ hq)
    have hmem : u ∈ decode R ⁻¹' S := Set.mem_preimage.mpr (hq'.symm ▸ hq)
    have hem : g u = f q := (he hmem).symm.trans (congrArg f hq')
    obtain ⟨hl',hu'⟩ := abs_le.mp (hf _ hq)
    change max (-T) (min T (g u)) = _
    rw [hem,min_eq_right hu',max_eq_right hl']

end JointPullback
#print axioms JointPullback.support_bound
#print axioms JointPullback.scalar_coord
#print axioms JointPullback.scalar_distance
#print axioms JointPullback.recover
#print axioms JointPullback.dist_decode
#print axioms JointPullback.extend
