import DirectLabels

/-!
# Projecting shifts of zero group totals onto prescribed free labels

The right inverse is linear and preserves the sup norm. Each unused label
takes the same correction within its group, so the correction is no larger
than the input, even when the dimension of the support is large.
-/
noncomputable section
open Finset DirectLabels
open scoped Classical
namespace SliceShift
set_option maxHeartbeats 1600000
variable {C E : Type} [Fintype C] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {N : ℕ} (G : Groups C (4*N+2)) (S T : Finset C)

/-- The tangent space preserving the frozen coordinates and the three log totals. -/
def shifts (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] : Submodule ℝ (C → E) where
  carrier := {u | (∀ i ∈ S, u i = 0) ∧
    (∑ i ∈ G.a, u i) = 0 ∧ (∑ i ∈ G.b, u i) = 0 ∧ (∑ i ∈ G.c, u i) = 0}
  zero_mem' := by simp
  add_mem' := by
    rintro u v ⟨hu,ha,hb,hc⟩ ⟨hv,hx,hy,hz⟩
    exact ⟨fun i hi => by simp [hu i hi,hv i hi], by simp [sum_add_distrib,ha,hx],
      by simp [sum_add_distrib,hb,hy], by simp [sum_add_distrib,hc,hz]⟩
  smul_mem' := by
    rintro c u ⟨hu,ha,hb,hc⟩
    exact ⟨fun i hi => by simp [hu i hi], by simp [← smul_sum,ha],
      by simp [← smul_sum,hb], by simp [← smul_sum,hc]⟩

def project : ↥(shifts G S E) →L[ℝ] (↥T → E) where
  toFun := fun u i => u.val i
  map_add' := fun _ _ => rfl
  map_smul' := fun _ _ => rfl
  cont := continuous_pi fun i => (continuous_apply i.val).comp continuous_subtype_val

def pad (z : ↥T → E) (i : C) := if hi : i ∈ T then z ⟨i,hi⟩ else 0

def total (A : Finset C) (z : ↥T → E) := ∑ i ∈ A ∩ (S ∪ T), pad T z i

def adjust (A : Finset C) (z : ↥T → E) :=
  -(((A \ (S ∪ T)).card : ℝ)⁻¹ • total S T A z)

def extend (z : ↥T → E) (i : C) :=
  if i ∈ S ∪ T then pad T z i else
  if i ∈ G.a then adjust S T G.a z else
  if i ∈ G.b then adjust S T G.b z else adjust S T G.c z

omit [Fintype C] in
theorem sizes (h : (S ∪ T).card ≤ N) {A : Finset C} (hA : A.card = 4*N+2) :
    0 < ((A \ (S ∪ T)).card : ℝ) ∧
    ((A ∩ (S ∪ T)).card : ℝ) ≤ (A \ (S ∪ T)).card := by
  have hc := card_sdiff_add_card_inter A (S ∪ T)
  have hi := card_le_card (show A ∩ (S ∪ T) ⊆ S ∪ T from inter_subset_right)
  constructor <;> exact_mod_cast (by omega : _)

omit [Fintype C] in
theorem balance (h : (S ∪ T).card ≤ N) {A : Finset C} (hA : A.card = 4*N+2)
    (z : ↥T → E) {u : C → E} (hp : ∀ i ∈ S ∪ T, u i = pad T z i)
    (hq : ∀ i ∈ A \ (S ∪ T), u i = adjust S T A z) : (∑ i ∈ A, u i) = 0 := by
  rw [← sum_inter_add_sum_diff A (S ∪ T) u,
    sum_congr rfl (fun i hi => hp i (mem_inter.mp hi).2),
    sum_congr (s₁ := A \ (S ∪ T)) rfl hq, sum_const,
    ← Nat.cast_smul_eq_nsmul ℝ, adjust, smul_neg, smul_inv_smul₀ (sizes S T h hA).1.ne']
  exact add_neg_cancel _

theorem extend_mem (hd : Disjoint S T) (h : (S ∪ T).card ≤ N) (z : ↥T → E) :
    extend G S T z ∈ shifts G S E := by
  have hp : ∀ i ∈ S ∪ T, extend G S T z i = pad T z i := fun i hi => if_pos hi
  refine ⟨?_,balance S T h G.ca z hp ?_,balance S T h G.cb z hp ?_,balance S T h G.cc z hp ?_⟩
  · intro i hi
    rw [hp i (mem_union_left _ hi)]
    exact dif_neg (disjoint_left.mp hd hi)
  · intro i hi
    simp [extend,(mem_sdiff.mp hi).1,(mem_sdiff.mp hi).2]
  · intro i hi
    have hb := (mem_sdiff.mp hi).1
    simp [extend,hb,(mem_sdiff.mp hi).2,disjoint_left.mp G.ab.symm hb]
  · intro i hi
    have hc := (mem_sdiff.mp hi).1
    simp [extend,(mem_sdiff.mp hi).2,disjoint_left.mp G.ac.symm hc,disjoint_left.mp G.bc.symm hc]

omit [Fintype C] [NormedSpace ℝ E] in
theorem pad_bound (z : ↥T → E) (i : C) : ‖pad T z i‖ ≤ ‖z‖ := by
  unfold pad
  split
  · exact norm_le_pi_norm _ _
  · simp

omit [Fintype C] in
theorem adjust_bound (h : (S ∪ T).card ≤ N) {A : Finset C} (hA : A.card = 4*N+2)
    (z : ↥T → E) : ‖adjust S T A z‖ ≤ ‖z‖ := by
  obtain ⟨hp,hs⟩ := sizes S T h hA
  rw [adjust,norm_neg,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hp.le),
    inv_mul_le_iff₀ hp]
  calc
    _ ≤ ∑ i ∈ A ∩ (S ∪ T), ‖pad T z i‖ := norm_sum_le _ _
    _ ≤ ∑ _i ∈ A ∩ (S ∪ T), ‖z‖ := sum_le_sum fun i _ => pad_bound T z i
    _ = _ := by rw [sum_const,nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right hs (norm_nonneg _)

theorem extend_bound (h : (S ∪ T).card ≤ N) (z : ↥T → E) :
    ‖extend G S T z‖ ≤ ‖z‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg z)).mpr fun i => ?_
  unfold extend
  split_ifs
  · exact pad_bound T z i
  · exact adjust_bound S T h G.ca z
  · exact adjust_bound S T h G.cb z
  · exact adjust_bound S T h G.cc z

theorem extend_at (z : ↥T → E) (i : ↥T) : extend G S T z i.val = z i := by
  simp [extend,pad,i.property]

def liftLinear (hd : Disjoint S T) (h : (S ∪ T).card ≤ N) :
    (↥T → E) →ₗ[ℝ] ↥(shifts G S E) where
  toFun z := ⟨extend G S T z,extend_mem G S T hd h z⟩
  map_add' z w := by
    have hp : pad T (z+w) = pad T z + pad T w := by
      ext i
      simp only [pad,Pi.add_apply]
      split <;> simp
    apply Subtype.ext
    change extend G S T (z+w) = extend G S T z + extend G S T w
    funext i
    simp only [extend,adjust,total,hp,Pi.add_apply,sum_add_distrib,smul_add]
    split_ifs <;> abel
  map_smul' c z := by
    have hp : pad T (c • z) = c • pad T z := by
      ext i
      simp only [pad,Pi.smul_apply]
      split <;> simp
    apply Subtype.ext
    change extend G S T (c • z) = c • extend G S T z
    funext i
    simp only [extend,adjust,total,hp,Pi.smul_apply,← smul_sum]
    split_ifs <;> simp [smul_comm _ c]

def lift (hd : Disjoint S T) (h : (S ∪ T).card ≤ N) :
    (↥T → E) →L[ℝ] ↥(shifts G S E) :=
  (liftLinear G S T hd h).mkContinuous 1 (fun z => by
    rw [one_mul]
    exact extend_bound G S T h z)

theorem right_inverse (hd : Disjoint S T) (h : (S ∪ T).card ≤ N) :
    Function.RightInverse (lift G S T hd h (E := E)) (project G S T) :=
  fun z => funext (extend_at G S T z)

theorem onto (hd : Disjoint S T) (h : (S ∪ T).card ≤ N) :
    Function.Surjective (project G S T (E := E)) :=
  (right_inverse G S T hd h).surjective

theorem lift_norm (hd : Disjoint S T) (h : (S ∪ T).card ≤ N) (z : ↥T → E) :
    ‖lift G S T hd h z‖ = ‖z‖ := by
  refine (extend_bound G S T h z).antisymm ?_
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i => ?_
  exact (congrArg norm (extend_at G S T z i)).symm.trans_le (norm_le_pi_norm _ i.val)

/-- The small shifts used for smoothing project onto the entire ball of
the same radius in every admissible collection of free coordinates. -/
theorem project_ball (hd : Disjoint S T) (h : (S ∪ T).card ≤ N) (r : ℝ) :
    project G S T (E := E) '' Metric.ball 0 r = Metric.ball 0 r := by
  ext z
  constructor
  · rintro ⟨u,hu,rfl⟩
    rw [Metric.mem_ball,dist_zero_right] at hu ⊢
    exact lt_of_le_of_lt ((pi_norm_le_iff_of_nonneg (norm_nonneg u)).mpr
      (fun i => norm_le_pi_norm u.val i.val)) hu
  · intro hz
    refine ⟨lift G S T hd h z,?_,right_inverse G S T hd h z⟩
    simpa only [Metric.mem_ball,dist_zero_right,lift_norm] using hz

end SliceShift
#print axioms SliceShift.right_inverse
#print axioms SliceShift.onto
#print axioms SliceShift.lift_norm
#print axioms SliceShift.project_ball
