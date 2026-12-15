import ContinuumTree

/-!
# Conditional means on product L²

For a finite product, integration against one coordinate defines a
contraction on scalar L². The fixed point equations for a list of
coordinates have representatives independent of every listed coordinate
pointwise. This last assertion does not follow just by choosing an
arbitrary representative of an L² class.
-/
noncomputable section
open MeasureTheory Finset Filter MarginalControl CellCoercivity
open Function (update)
namespace Continuum
namespace Canonical
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 220000

theorem norm_sq {Y : Type} [MeasurableSpace Y] {m : Measure Y} (u : Lp ℝ 2 m) :
    ‖u‖^2 = ∫ z, u z ^ 2 ∂m := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  simp only [real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]

variable {n : ℕ} {X : Fin n → Type} [∀ i, MeasurableSpace (X i)]
    (μ : ∀ i, Measure (X i)) [∀ i, IsProbabilityMeasure (μ i)]

abbrev Scalar := Lp ℝ 2 (Measure.pi μ)

theorem replace (i : Fin n) :
    MeasurePreserving (fun p : (∀ j, X j) × X i => update p.1 i p.2)
      ((Measure.pi μ).prod (μ i)) (Measure.pi μ) := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ _ => exact resample μ i

omit [∀ i, IsProbabilityMeasure (μ i)] in
def avg (i : Fin n) (v : (∀ j, X j) → ℝ) (z : ∀ j, X j) := ∫ r, v (update z i r) ∂μ i

theorem avg_congr (i : Fin n) {u v : (∀ j, X j) → ℝ} (h : u =ᵐ[Measure.pi μ] v) :
    avg μ i u =ᵐ[Measure.pi μ] avg μ i v := by
  filter_upwards [Measure.ae_ae_of_ae_prod ((replace μ i).quasiMeasurePreserving.ae h)] with z hz
  exact integral_congr_ae hz

theorem avg_mem (i : Fin n) (u : Scalar μ) : MemLp (avg μ i u) 2 (Measure.pi μ) :=
  mean_memLp ((Lp.memLp u).comp_measurePreserving (replace μ i))

def op (i : Fin n) (u : Scalar μ) : Scalar μ := (avg_mem μ i u).toLp _

theorem op_ae (i : Fin n) (u : Scalar μ) :
    (op μ i u : (∀ j, X j) → ℝ) =ᵐ[Measure.pi μ] avg μ i u :=
  (avg_mem μ i u).coeFn_toLp

theorem fiber (i : Fin n) (u : Scalar μ) :
    ∀ᵐ z ∂Measure.pi μ, Integrable (fun r => u (update z i r)) (μ i) :=
  (((Lp.memLp u).comp_measurePreserving (replace μ i)).integrable (by norm_num)).prod_right_ae

def linear (i : Fin n) : Scalar μ →ₗ[ℝ] Scalar μ where
  toFun := op μ i
  map_add' := by
    intro u v
    apply Lp.ext
    refine (op_ae μ i _).trans ((avg_congr μ i (Lp.coeFn_add u v)).trans ?_)
    filter_upwards [fiber μ i u, fiber μ i v, op_ae μ i u, op_ae μ i v,
      Lp.coeFn_add (op μ i u) (op μ i v)] with z hu hv heu hev he
    rw [he, Pi.add_apply, heu, hev]
    exact integral_add hu hv
  map_smul' := by
    intro c u
    apply Lp.ext
    refine (op_ae μ i _).trans ((avg_congr μ i (Lp.coeFn_smul c u)).trans ?_)
    filter_upwards [op_ae μ i u, Lp.coeFn_smul c (op μ i u)] with z heu he
    rw [RingHom.id_apply,he,Pi.smul_apply,heu]
    exact integral_smul c (fun t => u (update z i t))

theorem contraction (i : Fin n) (u : Scalar μ) : ‖op μ i u‖ ≤ ‖u‖ := by
  have hp := replace μ i
  let R := fun p : (∀ j, X j) × X i => update p.1 i p.2
  have hsq : Integrable (fun p => u (R p) ^ 2) ((Measure.pi μ).prod (μ i)) :=
    ((Lp.memLp u).comp_measurePreserving hp).integrable_sq
  have he : (∫ p, u (R p) ^ 2 ∂(Measure.pi μ).prod (μ i)) = ∫ z, u z ^ 2 ∂Measure.pi μ := by
    have hm : AEStronglyMeasurable (fun z => u z ^ 2) (((Measure.pi μ).prod (μ i)).map R) := by
      rw [show ((Measure.pi μ).prod (μ i)).map R = Measure.pi μ from hp.map_eq]
      exact (Lp.memLp u).integrable_sq.aestronglyMeasurable
    exact (integral_map hp.measurable.aemeasurable hm).symm.trans (by rw [hp.map_eq])
  suffices h : ‖op μ i u‖^2 ≤ ‖u‖^2 by nlinarith only [h,norm_nonneg u]
  rw [norm_sq,norm_sq,← he, integral_prod _ hsq]
  apply integral_mono_ae (Lp.memLp _).integrable_sq hsq.integral_prod_left
  filter_upwards [op_ae μ i u, fiber μ i u, hsq.prod_right_ae] with z hz h₁ h₂
  rw [hz]
  exact sq_mean_le h₁ h₂

def expect (i : Fin n) : Scalar μ →L[ℝ] Scalar μ :=
  (linear μ i).mkContinuous 1 (fun u => by rw [one_mul]; exact contraction μ i u)

theorem expect_ae (i : Fin n) (u : Scalar μ) {v : (∀ j, X j) → ℝ}
    (hv : (u : (∀ j, X j) → ℝ) =ᵐ[Measure.pi μ] v) :
    (expect μ i u : (∀ j, X j) → ℝ) =ᵐ[Measure.pi μ] avg μ i v :=
  (op_ae μ i u).trans (avg_congr μ i hv)

theorem joint_free (u : Scalar μ) (s : Finset (Fin n))
    (h : ∀ i ∈ s, expect μ i u = u) :
    ∃ v : (∀ j, X j) → ℝ, (u : (∀ j, X j) → ℝ) =ᵐ[Measure.pi μ] v ∧
      ∀ i ∈ s, ∀ z t, v (update z i t) = v z := by
  induction s using Finset.induction_on with
  | empty => exact ⟨u,EventuallyEq.rfl,by simp⟩
  | @insert i s hi ih =>
    obtain ⟨v,hv,he⟩ := ih (fun j hj => h j (mem_insert_of_mem hj))
    have hh := expect_ae μ i u hv
    rw [h i (mem_insert_self _ _)] at hh
    refine ⟨avg μ i v,hh,?_⟩
    intro j hj z t
    rcases mem_insert.mp hj with rfl|hj
    · simp only [avg,Function.update_idem]
    · have hji : j ≠ i := fun e => hi (e ▸ hj)
      simp only [avg,Function.update_comm hji,he j hj]
end Canonical
end Continuum
#print axioms Continuum.Canonical.contraction
#print axioms Continuum.Canonical.joint_free
