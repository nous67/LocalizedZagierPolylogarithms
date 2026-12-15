import TorusMultiply
import TraceLift

/-!
# From coordinate chord bounds to the trace-dual lattice

Use the principal argument to lift the torus frequency once. For each
difference w, round the transpose coordinates of the integral multiplier
A*w. The largest basis chord bounds every rounding error, so one rounded
lattice point controls all infinite places simultaneously.
-/

noncomputable section
open NumberField WeightFive.FourierCount TorusCharacter TorusMultiply Finset
open scoped Classical Real

namespace ChordLift

def representative (x : UnitAddCircle) : ℝ :=
  Complex.arg (AddCircle.toCircle x) / (2 * π)

theorem representative_coe (x : UnitAddCircle) :
    (representative x : UnitAddCircle) = x := by
  apply AddCircle.injective_toCircle one_ne_zero
  rw [representative, AddCircle.toCircle_apply_mk, div_one,
    mul_div_cancel₀ _ Real.two_pi_pos.ne', Circle.exp_arg]

theorem representative_abs (x : UnitAddCircle) : |representative x| ≤ 1/2 := by
  rw [representative,abs_div,abs_of_pos Real.two_pi_pos,div_le_iff₀ Real.two_pi_pos]
  exact (Complex.abs_arg_le_pi _).trans_eq (by ring)

/-- In turns, the torus distance is at most one quarter of the chord. -/
theorem chord (x : UnitAddCircle) :
    ‖x‖ ≤ ‖(AddCircle.toCircle x : ℂ) - 1‖ / 4 := by
  have hs : ‖x‖ = |representative x| := by
    have h := (AddCircle.norm_coe_eq_abs_iff 1 one_ne_zero).mpr
      (show |representative x| ≤ |(1:ℝ)|/2 by simpa using representative_abs x)
    rwa [representative_coe] at h
  have hn : ‖(AddCircle.toCircle x : ℂ)‖ = 1 := Circle.norm_coe _
  have h := Complex.angle_le_mul_norm_sub hn (norm_one (α := ℂ))
  rw [Complex.angle_one_right (norm_ne_zero_iff.mp (hn.trans_ne one_ne_zero))] at h
  rw [hs,representative,abs_div,abs_of_pos Real.two_pi_pos,div_le_iff₀ Real.two_pi_pos]
  exact h.trans_eq (by ring)

theorem round_bound (x : ℝ) :
    |(round x : ℝ) - x| ≤ ‖(AddCircle.toCircle (x : UnitAddCircle) : ℂ) - 1‖ / 4 := by
  rw [abs_sub_comm, ← UnitAddCircle.norm_eq]
  exact chord _

variable {F : Type} [Field F] [NumberField F]

def defect (A : 𝓞 F) (α : UnitAddTorus (Axis F)) (w : 𝓞 F) (i : Axis F) : ℝ :=
  ‖phase (coords F) (A * RingOfIntegers.basis F i * w) α - 1‖

theorem maximizer (A : 𝓞 F) (α : UnitAddTorus (Axis F)) :
    ∃ h : 𝓞 F → Axis F, ∀ w i, defect A α w i ≤ defect A α w (h w) := by
  have hn : 0 < Fintype.card (Axis F) := by
    rw [← Module.finrank_eq_card_chooseBasisIndex,RingOfIntegers.rank]
    exact Module.finrank_pos
  letI := Fintype.card_pos_iff.mp hn
  have hm (w : 𝓞 F) := exists_max_image univ (defect A α w) univ_nonempty
  choose h _ hh using hm
  exact ⟨h,fun w i => hh w i (mem_univ i)⟩

theorem defect_eq (A : 𝓞 F) (α : UnitAddTorus (Axis F)) (w : 𝓞 F) (i : Axis F) :
    defect A α w i = ‖(AddCircle.toCircle (multiply (A*w) α i) : ℂ) - 1‖ := by
  rw [defect, ← phase_basis, phase_multiply, mul_right_comm A w]

theorem real_lift (α : UnitAddTorus (Axis F)) :
    ∃ β : Axis F → ℝ, (∀ i, (β i : UnitAddCircle) = α i) ∧ (∀ i, |β i| ≤ 1/2) :=
  ⟨fun i => representative (α i), fun i => representative_coe (α i),
    fun i => representative_abs (α i)⟩

theorem coe_sum {I : Type*} [Fintype I] (n : I → ℤ) (y : I → ℝ) :
    ((∑ j, (n j : ℝ) * y j : ℝ) : UnitAddCircle) =
      ∑ j, n j • (y j : UnitAddCircle) := by
  let f : ℝ →+ UnitAddCircle := QuotientAddGroup.mk' (AddSubgroup.zmultiples (1:ℝ))
  change f (∑ j, (n j : ℝ) * y j) = _
  rw [map_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [← zsmul_eq_mul,map_zsmul]
  rfl

theorem coe_transpose (a : 𝓞 F) (α : UnitAddTorus (Axis F)) (β : Axis F → ℝ)
    (hβ : ∀ j, (β j : UnitAddCircle) = α j) (i : Axis F) :
    ((∑ j, (coords F (a * RingOfIntegers.basis F i) j : ℝ) * β j : ℝ) : UnitAddCircle) =
      multiply a α i := by
  rw [coe_sum]
  simp_rw [hβ]
  rfl

theorem coordinates (A : 𝓞 F) (α : UnitAddTorus (Axis F)) (β : Axis F → ℝ)
    (hβ : ∀ j, (β j : UnitAddCircle) = α j) (w : 𝓞 F) (h : Axis F)
    (hh : ∀ i, defect A α w i ≤ defect A α w h) :
    let y := fun i => ∑ j, (coords F (A*w * RingOfIntegers.basis F i) j : ℝ) * β j
    ‖(fun i => (round (y i) : ℝ)) - y‖ ≤ defect A α w h / 4 := by
  intro y
  have hd : 0 ≤ defect A α w h := norm_nonneg _
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => ?_
  rw [Pi.sub_apply, Real.norm_eq_abs]
  refine (round_bound (y i)).trans ((le_of_eq ?_).trans
    (div_le_div_of_nonneg_right (hh i) (by norm_num : (0:ℝ) ≤ 4)))
  rw [defect_eq]
  unfold y
  rw [coe_transpose _ _ _ hβ]

/-- A single lattice point obtained by rounding all transpose coordinates. -/
def rounded (A : 𝓞 F) (β : Axis F → ℝ) (w : 𝓞 F) : F :=
  TraceLift.lattice F (fun i => round (TraceLift.transpose F (A*w) β i))

theorem rounded_mem (A : 𝓞 F) (β : Axis F → ℝ) (w : 𝓞 F) :
    rounded A β w ∈ SlopeCount.dual F :=
  TraceLift.lattice_mem F _

theorem place_bound (A : 𝓞 F) (α : UnitAddTorus (Axis F)) (β : Axis F → ℝ)
    (hβ : ∀ i, (β i : UnitAddCircle) = α i) (w : 𝓞 F) (h : Axis F)
    (hh : ∀ i, defect A α w i ≤ defect A α w h) (v : InfinitePlace F) :
    ‖v.embedding (rounded A β w) - v.embedding (algebraMap (𝓞 F) F A) *
      TraceLift.lift F β v * v.embedding (algebraMap (𝓞 F) F w)‖ ≤
        TraceLift.width F * (defect A α w h / 4) := by
  have he : v.embedding (algebraMap (𝓞 F) F A) * TraceLift.lift F β v *
      v.embedding (algebraMap (𝓞 F) F w) =
      TraceLift.lift F (TraceLift.transpose F (A*w) β) v := by
    rw [TraceLift.lift_transpose, map_mul, map_mul]
    ac_rfl
  rw [he, rounded,TraceLift.embedding_lattice]
  exact (TraceLift.lip F _ _ _).trans
    (mul_le_mul_of_nonneg_left (coordinates A α β hβ w h hh) (TraceLift.width_nonneg F))

/-- The choice of the real representative and the direction of largest
defect works simultaneously for all differences and infinite places. -/
theorem approximate (A : 𝓞 F) (α : UnitAddTorus (Axis F)) :
    ∃ (β : Axis F → ℝ) (h : 𝓞 F → Axis F) (l : 𝓞 F → F),
      (∀ i, (β i : UnitAddCircle) = α i) ∧
      (∀ w i, defect A α w i ≤ defect A α w (h w)) ∧
      (∀ w, l w ∈ SlopeCount.dual F) ∧
      ∀ (w : 𝓞 F) (v : InfinitePlace F),
        ‖v.embedding (l w) - v.embedding (algebraMap (𝓞 F) F A) * TraceLift.lift F β v *
          v.embedding (algebraMap (𝓞 F) F w)‖ ≤ TraceLift.width F * defect A α w (h w) := by
  obtain ⟨β,hβ,_⟩ := real_lift α
  obtain ⟨h,hh⟩ := maximizer A α
  refine ⟨β,h,rounded A β,hβ,hh,rounded_mem A β,?_⟩
  intro w v
  exact (place_bound A α β hβ w _ (hh w) v).trans
    (mul_le_mul_of_nonneg_left (div_le_self (norm_nonneg _) (by norm_num))
      (TraceLift.width_nonneg F))

/-- A scaled chord cutoff gives the simultaneous error bound needed for
the determinant count. -/
theorem cutoff (A : 𝓞 F) (α : UnitAddTorus (Axis F)) (β : Axis F → ℝ)
    (hβ : ∀ i, (β i : UnitAddCircle) = α i) (w : 𝓞 F) (h : Axis F)
    (hh : ∀ i, defect A α w i ≤ defect A α w h) {U T : ℝ} (hu : 0 < U)
    (hw : U * defect A α w h ≤ T) (v : InfinitePlace F) :
    ‖v.embedding (rounded A β w) - v.embedding (algebraMap (𝓞 F) F A) *
      TraceLift.lift F β v * v.embedding (algebraMap (𝓞 F) F w)‖ ≤
        TraceLift.width F * (T / U) := by
  refine (place_bound A α β hβ w h hh v).trans
    (mul_le_mul_of_nonneg_left ?_ (TraceLift.width_nonneg F))
  exact (div_le_self (norm_nonneg _) (by norm_num)).trans ((le_div_iff₀' hu).mpr hw)

end ChordLift
#print axioms ChordLift.representative_coe
#print axioms ChordLift.representative_abs
#print axioms ChordLift.chord
#print axioms ChordLift.round_bound
#print axioms ChordLift.maximizer
#print axioms ChordLift.defect_eq
#print axioms ChordLift.real_lift
#print axioms ChordLift.coe_sum
#print axioms ChordLift.coe_transpose
#print axioms ChordLift.coordinates
#print axioms ChordLift.rounded_mem
#print axioms ChordLift.place_bound
#print axioms ChordLift.approximate
#print axioms ChordLift.cutoff
