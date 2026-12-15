import ContinuumSpace

/-!
# Measurements from strict positivity

An injective measurement is automatic when the marginal pairing is
symmetric and strictly positive on nonzero centered fields. The range
uses the pairing itself as inner product. It need not be complete.
Boundedness follows from the supremum bound for the continuous kernel.
-/
noncomputable section
open MeasureTheory Finset Filter MarginalControl CellCoercivity
namespace Continuum
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 220000

section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

structure Measurement (B : E → E → ℝ) where
  G : Type
  [ng : NormedAddCommGroup G]
  [ip : InnerProductSpace ℝ G]
  T : E →L[ℝ] G
  injective : Function.Injective T
  pairing : ∀ x y, inner ℝ (T x) (T y) = B x y

attribute [local instance] Measurement.ng Measurement.ip

/-- Separate type for the range, to keep the two norms distinct. -/
def RangeCopy (E : Type) := E

instance : AddCommGroup (RangeCopy E) := inferInstanceAs (AddCommGroup E)
instance : Module ℝ (RangeCopy E) := inferInstanceAs (Module ℝ E)

def measurement (B : E → E → ℝ) (hs : ∀ x y, B y x = B x y)
    (ha : ∀ x y z, B (x+y) z = B x z + B y z)
    (hm : ∀ x y (c : ℝ), B (c • x) y = c * B x y)
    (hp : ∀ x, x ≠ 0 → 0 < B x x)
    (C : ℝ) (hc : 0 ≤ C) (hb : ∀ x, B x x ≤ C * ‖x‖^2) :
    Measurement B := by
  let L : E →ₗ[ℝ] RangeCopy E := {
    toFun := fun x => x, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  let H : InnerProductSpace.Core ℝ (RangeCopy E) := {
    inner := B
    conj_inner_symm := hs
    add_left := ha
    smul_left := hm
    re_inner_nonneg := by
      intro x
      change 0 ≤ B x x
      by_cases hx : (x : E) = 0
      · rw [hx]
        have h := ha 0 0 0
        rw [zero_add] at h
        linarith
      · exact (hp x hx).le
    definite := fun x he => by
      exact Classical.byContradiction fun h => (hp x h).ne' he }
  letI : NormedAddCommGroup (RangeCopy E) := H.toNormedAddCommGroup
  letI : InnerProductSpace ℝ (RangeCopy E) := InnerProductSpace.ofCore H
  have h : ∀ x, ‖L x‖ ≤ Real.sqrt C * ‖x‖ := by
    intro x
    have he : ‖L x‖^2 ≤ (Real.sqrt C * ‖x‖)^2 := by
      rw [← real_inner_self_eq_norm_sq,mul_pow,Real.sq_sqrt hc]
      exact hb x
    exact le_of_sq_le_sq he (by positivity)
  exact {
    G := RangeCopy E, T := L.mkContinuous _ h,
    injective := fun _ _ he => he, pairing := fun _ _ => rfl }
end

section Pair
variable {I Z E : Type} [Fintype I] [MeasurableSpace Z]
    [TopologicalSpace Z] [CompactSpace Z] [OpensMeasurableSpace Z]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {ν : Measure Z} {g : E → Z → I → ℝ}

def form (ν : Measure Z) (g : E → Z → I → ℝ) (K : Z → I → I → ℝ) (x y : E) :=
  ∫ z, bilinear (K z) (g x z) (g y z) ∂ν

theorem form_exists (d : Realization ν g) (K : Z → I → I → ℝ)
    (hc : ∀ a b, Continuous (fun z => K z a b))
    (hs : ∀ z a b, K z b a = K z a b)
    (hp : ∀ x, x ≠ 0 → 0 < ∫ z, quadratic (K z) (g x z) ∂ν) :
    Nonempty (Measurement (form ν g K)) := by
  have hK : Continuous K := continuous_pi fun a => continuous_pi fun b => hc a b
  obtain ⟨R,hR⟩ := isCompact_univ.exists_bound_of_continuousOn hK.continuousOn
  have hb (z : Z) (a b : I) : |K z a b| ≤ |R| := by
    rw [← Real.norm_eq_abs]
    exact (norm_le_pi_norm _ b).trans ((norm_le_pi_norm _ a).trans
      ((hR z (Set.mem_univ _)).trans (le_abs_self _)))
  have hi (x y : E) : Integrable (fun z => bilinear (K z) (g x z) (g y z)) ν :=
    integrable_pair (d.sq x) (d.sq y) (fun a b => (hc a b).measurable) hb
  refine ⟨measurement _ ?_ ?_ ?_ hp (Fintype.card I * |R|) (by positivity) ?_⟩
  · intro x y
    apply integral_congr_ae
    refine Eventually.of_forall fun z => ?_
    simp only [bilinear]
    rw [sum_comm]
    refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
    rw [hs z a b, mul_comm (g y z b)]
  · intro x y w
    unfold form
    rw [← integral_add (hi x w) (hi y w)]
    apply integral_congr_ae
    filter_upwards [d.add x y] with z hz
    simp only [hz,bilinear,Pi.add_apply,add_mul,mul_add,sum_add_distrib]
  · intro x y c
    unfold form
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [d.smul c x] with z hz
    simp only [hz,bilinear,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
    exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => by ring
  · intro x
    have he := MarginalControl.discrepancy (g x) K (fun _ _ _ => 0) (d.sq x)
      (hi x x) (by simp [quadratic]) (abs_nonneg R)
      (Eventually.of_forall fun z a b => by simpa only [sub_zero] using hb z a b)
    have hz : (∫ z, quadratic (fun _ _ => 0) (g x z) ∂ν) = 0 := by simp [quadratic]
    rw [hz,sub_zero,d.energy] at he
    exact (le_abs_self _).trans he

end Pair
end Continuum
#print axioms Continuum.measurement
#print axioms Continuum.form_exists
