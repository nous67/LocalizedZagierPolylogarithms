import ContinuumL2

/-!
# The canonical Hilbert space of centered components

Use one scalar L² space over the entire product for each component.
The conditions killing padded slots, annihilating active-coordinate
means and fixing inactive-coordinate means are closed linear equations.
Norm and linearity agree with integration of the chosen representatives.
-/
noncomputable section
open MeasureTheory Finset Filter MarginalControl CellCoercivity
open Function (update)
namespace Continuum.Canonical
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 220000

variable {n : ℕ} {X : Fin n → Type} [∀ i, MeasurableSpace (X i)]
    (μ : ∀ i, Measure (X i)) [∀ i, IsProbabilityMeasure (μ i)]
    {I : Type} [Fintype I] (live : I → Prop) (dep : Fin n → I → Prop)

abbrev Ambient (I : Type) := PiLp 2 (fun _ : I => Scalar μ)

def space : Submodule ℝ (Ambient μ I) where
  carrier := {u | (∀ a, ¬live a → u a = 0) ∧
    (∀ a i, dep i a → expect μ i (u a) = 0) ∧
    (∀ a i, ¬dep i a → expect μ i (u a) = u a)}
  zero_mem' := by simp
  add_mem' := by
    intro x y hx hy
    refine ⟨fun a ha => ?_,fun a i ha => ?_,fun a i ha => ?_⟩
    · simp only [PiLp.add_apply,hx.1 a ha,hy.1 a ha,add_zero]
    · simp only [PiLp.add_apply,map_add,hx.2.1 a i ha,hy.2.1 a i ha,add_zero]
    · simp only [PiLp.add_apply,map_add,hx.2.2 a i ha,hy.2.2 a i ha]
  smul_mem' := by
    intro r x hx
    refine ⟨fun a ha => ?_,fun a i ha => ?_,fun a i ha => ?_⟩
    · simp only [PiLp.smul_apply,hx.1 a ha,smul_zero]
    · simp only [PiLp.smul_apply,map_smul,hx.2.1 a i ha,smul_zero]
    · simp only [PiLp.smul_apply,map_smul,hx.2.2 a i ha]

theorem closed : IsClosed (space μ live dep : Set (Ambient μ I)) := by
  have hc (a : I) : Continuous (fun u : Ambient μ I => u a) := PiLp.continuous_apply _ _ a
  change IsClosed {u : Ambient μ I | (∀ a, ¬live a → u a = 0) ∧
    (∀ a i, dep i a → expect μ i (u a) = 0) ∧
    (∀ a i, ¬dep i a → expect μ i (u a) = u a)}
  simp only [Set.setOf_and, Set.setOf_forall]
  refine IsClosed.inter ?_ (IsClosed.inter ?_ ?_)
  · exact isClosed_iInter fun a => isClosed_iInter fun _ => isClosed_eq (hc a) continuous_const
  · exact isClosed_iInter fun a => isClosed_iInter fun i => isClosed_iInter fun _ =>
      isClosed_eq ((expect μ i).continuous.comp (hc a)) continuous_const
  · exact isClosed_iInter fun a => isClosed_iInter fun i => isClosed_iInter fun _ =>
      isClosed_eq ((expect μ i).continuous.comp (hc a)) (hc a)

instance complete : CompleteSpace (space μ live dep) :=
  @IsClosed.completeSpace_coe _ _ _ _ (closed μ live dep)

theorem rep (x : space μ live dep) (a : I) :
    ∃ v : (∀ j, X j) → ℝ, (x.val a : (∀ j, X j) → ℝ) =ᵐ[Measure.pi μ] v ∧
      ∀ i, ¬dep i a → ∀ z t, v (update z i t) = v z := by
  classical
  let s := Finset.univ.filter fun i => ¬dep i a
  obtain ⟨v,hv,he⟩ := joint_free μ (x.val a) s
    (fun i hi => x.property.2.2 a i (mem_filter.mp hi).2)
  exact ⟨v,hv,fun i hi => he i (mem_filter.mpr ⟨mem_univ i,hi⟩)⟩

def field (x : space μ live dep) (z : ∀ j, X j) (a : I) : ℝ :=
  (rep μ live dep x a).choose z

theorem field_ae (x : space μ live dep) (a : I) :
    (x.val a : (∀ j, X j) → ℝ) =ᵐ[Measure.pi μ] (fun z => field μ live dep x z a) :=
  (rep μ live dep x a).choose_spec.1

theorem field_mem (x : space μ live dep) (a : I) :
    MemLp (fun z => field μ live dep x z a) 2 (Measure.pi μ) :=
  (memLp_congr_ae (field_ae μ live dep x a)).mp (Lp.memLp _)

theorem realization : Realization (Measure.pi μ) (field μ live dep) where
  sq := field_mem μ live dep
  energy := by
    intro x
    change (∫ z, ∑ a, (field μ live dep x z a) ^ 2 ∂Measure.pi μ) = ‖x.val‖^2
    rw [PiLp.norm_sq_eq_of_L2, integral_finset_sum _ (fun a _ => (field_mem μ live dep x a).integrable_sq)]
    refine sum_congr rfl fun a _ => ?_
    rw [norm_sq]
    apply integral_congr_ae
    filter_upwards [field_ae μ live dep x a] with z hz
    rw [hz]
  add := by
    intro x y
    refine (show (∀ᵐ z ∂Measure.pi μ, ∀ a, field μ live dep (x+y) z a =
      field μ live dep x z a + field μ live dep y z a) from ?_).mono (fun _ hz => funext hz)
    refine ae_all_iff.mpr fun a => ?_
    filter_upwards [field_ae μ live dep (x+y) a, field_ae μ live dep x a, field_ae μ live dep y a,
      Lp.coeFn_add (x.val a) (y.val a)] with z h hx hy he
    rw [← h,← hx,← hy]
    exact he
  smul := by
    intro r x
    refine (show (∀ᵐ z ∂Measure.pi μ, ∀ a, field μ live dep (r • x) z a =
      r • field μ live dep x z a) from ?_).mono (fun _ hz => funext hz)
    refine ae_all_iff.mpr fun a => ?_
    filter_upwards [field_ae μ live dep (r • x) a, field_ae μ live dep x a,
      Lp.coeFn_smul r (x.val a)] with z h hx he
    rw [← h, ← hx]
    exact he

theorem centered (x : space μ live dep) : Centered μ live dep (field μ live dep x) where
  sq := field_mem μ live dep x
  pad := by
    refine ae_all_iff.mpr fun a => ?_
    by_cases ha : live a
    · exact Eventually.of_forall fun _ h => False.elim (h ha)
    · have he := field_ae μ live dep x a
      rw [x.property.1 a ha] at he
      filter_upwards [he,Lp.coeFn_zero ℝ 2 (Measure.pi μ)] with z hz h _
      exact hz.symm.trans h
  free := fun i a => (rep μ live dep x a).choose_spec.2 i
  centered := by
    intro i a ha
    have he := expect_ae μ i _ (field_ae μ live dep x a)
    rw [x.property.2.1 a i ha] at he
    exact he.symm.trans (Lp.coeFn_zero ℝ 2 (Measure.pi μ))

theorem full : Full μ live dep (field μ live dep) where
  lift := centered μ live dep
  onto := by
    intro v h
    let u : Ambient μ I := WithLp.toLp 2 (fun a => (h.sq a).toLp _)
    have hu (a : I) : (u a : (∀ j, X j) → ℝ) =ᵐ[Measure.pi μ] (fun z => v z a) :=
      (h.sq a).coeFn_toLp
    have hm : u ∈ space μ live dep := by
      refine ⟨fun a ha => ?_,fun a i ha => ?_,fun a i ha => ?_⟩
      · apply Lp.ext
        filter_upwards [h.pad,hu a,Lp.coeFn_zero ℝ 2 (Measure.pi μ)] with z hz he h₀
        exact (he.trans (hz a ha)).trans h₀.symm
      · apply Lp.ext
        filter_upwards [h.centered i a ha, expect_ae μ i _ (hu a),Lp.coeFn_zero ℝ 2 (Measure.pi μ)]
          with z hz he h₀
        exact (he.trans hz).trans h₀.symm
      · apply Lp.ext
        refine (expect_ae μ i _ (hu a)).trans (EventuallyEq.trans ?_ (hu a).symm)
        exact Eventually.of_forall fun z => by simp [avg,h.free i a ha]
    let x : space μ live dep := ⟨u,hm⟩
    refine ⟨x,?_⟩
    have he : ∀ᵐ z ∂Measure.pi μ, ∀ a, field μ live dep x z a = v z a :=
      ae_all_iff.mpr fun a => (field_ae μ live dep x a).symm.trans (hu a)
    exact he.mono fun _ hz => funext hz

end Continuum.Canonical
#print axioms Continuum.Canonical.closed
#print axioms Continuum.Canonical.complete
#print axioms Continuum.Canonical.realization
#print axioms Continuum.Canonical.full
