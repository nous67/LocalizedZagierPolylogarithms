import SourceZagier
import ZagierFinal

/-!
# From a rational rank upper bound to a full regulator comparison

The argument uses the actual global periods of the repository. Each integral
cycle is allowed an arbitrary preimage. The upper bound is only required on
the rational ambient space, in the current weight. No lattice or formula for
a zeta value is needed to recover exact rank and rationality.
-/
noncomputable section
open scoped Classical TensorProduct
open Module NumberField PeriodCriterion ZagierIntegral ZagierReference
namespace BBDR.UpperRank
set_option maxHeartbeats 6800000
set_option synthInstance.maxHeartbeats 490000
set_option synthInstance.maxSize 950
set_option maxRecDepth 4400

variable (F : Type) [Field F] [NumberField F] (i : ℕ)
  {E : Type} [AddCommGroup E] [Module ℚ E] (r : E →ₗ[ℚ] Reg F i)

def Upper : Prop :=
  Module.Finite ℚ E ∧ finrank ℚ E ≤ Fintype.card (Place F (i+2))

/-- A specified rational basis, whose period vectors form a real basis. -/
def Full : Prop :=
  ∃ (b : Basis (Place F (i+2)) ℚ E) (a : Basis (Place F (i+2)) ℝ (Reg F i)),
    ∀ j, r (b j) = a j

theorem full_of_lower (hu : Upper F i (E := E)) (hp : ContainsPeriods F i r)
    (lower : ∀ j, j < i → RationalPeriods F (globalValues F) j) :
    Full F i r := by
  obtain ⟨hf,hu⟩ := hu
  letI := hf
  obtain ⟨w,hw,hs,hd⟩ := Zagier.integral_cycles F i one_pos lower
  have h : ∀ j, ∃ y, r y = classicalColumn F i (w j) := by
    intro j
    obtain ⟨y,hy⟩ := hp ⟨w j,hw j⟩
    exact ⟨y,hy.trans (classical_eq F _ i (global_agrees F i 1) _ (hs j))⟩
  choose y hy using h
  have hi := ((basis F i).is_basis_iff_det.mpr (isUnit_iff_ne_zero.mpr hd)).1
  have hyi : LinearIndependent ℚ y := by
    apply LinearIndependent.of_comp r
    rw [show r ∘ y = (fun j => classicalColumn F i (w j)) from funext hy]
    exact hi.restrict_scalars' ℚ
  have hd' := le_antisymm hyi.fintype_card_le_finrank hu
  let b := Basis.mk hyi (hyi.span_eq_top_of_card_eq_finrank' hd').ge
  let a := Basis.mk hi (hi.span_eq_top_of_card_eq_finrank'
    (Module.finrank_eq_card_basis (basis F i)).symm).ge
  exact ⟨b,a,fun j => by simp only [b,a,Basis.coe_mk]; exact hy j⟩

theorem real_coords (b : Basis (Place F (i+2)) ℚ E)
    (a : Basis (Place F (i+2)) ℝ (Reg F i)) (h : ∀ j, r (b j) = a j)
    (x : E) (j : Place F (i+2)) :
    a.coord j (r x) = (b.repr x j : ℝ) := by
  conv_lhs => rw [← b.sum_repr x]
  rw [map_sum,map_sum]
  simp only [map_smul, h, ← Rat.cast_smul_eq_qsmul ℝ, smul_eq_mul,
    Basis.coord_apply, Basis.repr_self, Finsupp.single_apply]
  simp

theorem rational (hp : ContainsPeriods F i r) (h : Full F i r) :
    RationalPeriods F (globalValues F) i := by
  obtain ⟨b,a,he⟩ := h
  refine ⟨a, fun x hx j => ?_⟩
  let u : Primitives F (globalValues F) i := ⟨x,hx⟩
  obtain ⟨z,hz⟩ := onCycles_surjective F (globalValues F) i u
  obtain ⟨y,hy⟩ := hp z
  have heq : r y = π F (globalValues F) i x := by
    rw [hy, ← onCycles_period, hz]
  exact ⟨b.repr y j, heq ▸ real_coords F i r b a he y j⟩

theorem exact_rank (h : Full F i r) :
    finrank ℚ E = Fintype.card (Place F (i+2)) ∧ Function.Injective r := by
  obtain ⟨b,a,he⟩ := h
  refine ⟨finrank_eq_card_basis b, LinearMap.injective_of_linearIndependent b.span_eq ?_⟩
  rw [show r ∘ ⇑b = ⇑a from funext he]
  exact a.linearIndependent.restrict_scalars' ℚ

variable {K : ℕ → Type} [∀ j, AddCommGroup (K j)] [∀ j, Module ℚ (K j)]
  (ρ : ∀ j, K j →ₗ[ℚ] Reg F j)

/-- Strong induction needs only upper bounds and individual cycle lifts. -/
theorem through_weight (hu : ∀ j ≤ i, Upper F j (E := K j))
    (hp : ∀ j ≤ i, ContainsPeriods F j (ρ j)) :
    Full F i (ρ i) ∧ RationalPeriods F (globalValues F) i := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    have step := full_of_lower F i (ρ i) (hu i le_rfl) (hp i le_rfl) fun j hj =>
      (ih j hj (fun k hk => hu k (hk.trans hj.le)) (fun k hk => hp k (hk.trans hj.le))).2
    exact ⟨step,rational F i (ρ i) (hp i le_rfl) step⟩

end BBDR.UpperRank
#print axioms BBDR.UpperRank.through_weight
#print axioms BBDR.UpperRank.exact_rank
