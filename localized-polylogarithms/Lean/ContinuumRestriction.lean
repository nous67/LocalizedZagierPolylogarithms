import ContinuumProduct

/-!
# Uniform coercivity on compact products from active slices

Only components involving the selected coordinate survive the residual.
The assumption on the smaller slices is restricted to these active
components. Orthogonal projections, the joint approximation, all
measurability and small-oscillation conditions and the associated
finite-dimensional range are deduced here.
-/

noncomputable section
open MeasureTheory Finset Filter MarginalControl CellCoercivity
open scoped InnerProductSpace
namespace Continuum
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 260000

variable {n : ℕ} {X : Fin (n+1) → Type} [∀ i, MeasurableSpace (X i)]
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {I : Type*} [Fintype I]
    {μ : ∀ i, Measure (X i)} [∀ i, IsProbabilityMeasure (μ i)]
    {g : E → (∀ j, X j) → I → ℝ}
    {active : Fin (n+1) → I → Prop}

/-- Representative-level variable dependence of each component. -/
def Supports (active : Fin (n+1) → I → Prop) (g : E → (∀ j, X j) → I → ℝ) : Prop :=
  ∀ i a, ¬active i a → ∀ (x : E) (y : Rest X i) (u v : X i),
    g x (insert X i (y,u)) a = g x (insert X i (y,v)) a

/-- The only test vectors used at level p-1 have components supported
on indices active at the removed coordinate. -/
def SliceGap (μ : ∀ i, Measure (X i)) (g : E → (∀ j, X j) → I → ℝ)
    (active : Fin (n+1) → I → Prop) (K : (∀ j, X j) → I → I → ℝ) (γ : ℝ) : Prop :=
  ∀ i x, ∀ᵐ r ∂μ i,
    (∀ᵐ y ∂others μ i, ∀ a, ¬active i a → g x (insert X i (y,r)) a = 0) →
    γ * (∫ y, sizeSq (g x (insert X i (y,r))) ∂others μ i) ≤
      ∫ y, quadratic (K (insert X i (y,r))) (g x (insert X i (y,r))) ∂others μ i

/-- Cell averaging fixes every component independent of the chosen coordinate. -/
theorem inactive (d : Realization (Measure.pi μ) g) (hs : Supports active g)
    (i : Fin (n+1)) (c : Cells (μ i)) {x y : E}
    (hx : IsAverage (μ i) (others μ i) (fun u z => g u (insert X i z)) c.c x y) :
    ∀ᵐ r ∂μ i, ∀ᵐ z ∂others μ i, ∀ a, ¬active i a → g (x-y) (insert X i (z,r)) a = 0 := by
  refine Measure.ae_ae_of_ae_prod (p := fun w : X i × Rest X i => ∀ a, ¬active i a →
    g (x-y) (insert X i w.swap) a = 0) ?_
  have he : ∀ᵐ w ∂(others μ i).prod (μ i), ∀ a, ¬active i a →
      g (x-y) (insert X i w) a = 0 := by
    filter_upwards [hx,(d.pull (preserving μ i)).sub x y] with w hw hh a ha
    rw [hh a, hw a, sub_eq_zero, mean]
    have eq : (fun r => g x (insert X i (w.1,r)) a) =
        fun _ : X i => g x (insert X i w) a := funext fun r => hs i a ha x w.1 r w.2
    rw [eq, setIntegral_const, smul_eq_mul, mul_div_cancel_left₀ _ (c.pos _).ne']
  exact Measure.measurePreserving_swap.quasiMeasurePreserving.ae he

section Topology
variable [∀ i, TopologicalSpace (X i)] [∀ i, CompactSpace (X i)]
  [∀ i, SecondCountableTopology (X i)] [∀ i, OpensMeasurableSpace (X i)]

omit [∀ i, CompactSpace (X i)] [∀ i, SecondCountableTopology (X i)]
  [∀ i, OpensMeasurableSpace (X i)] in
theorem continuous_insert (i : Fin (n+1)) : Continuous (insert X i) := by
  apply continuous_pi
  intro j
  induction j using i.succAboveCases with
  | x => simpa only [insert_apply, Fin.insertNth_apply_same] using
      (continuous_snd : Continuous fun z : Rest X i × X i => z.2)
  | p l =>
    simp only [insert_apply,Fin.insertNth_apply_succAbove]
    exact (continuous_apply l).comp continuous_fst

variable {K : (∀ j, X j) → I → I → ℝ}

omit [∀ i, SecondCountableTopology (X i)] [∀ i, OpensMeasurableSpace (X i)]
  [∀ i, MeasurableSpace (X i)] in
theorem bounded (hc : ∀ a b, Continuous (fun z => K z a b)) :
    ∃ B : ℝ, ∀ z i j, |K z i j| ≤ B := by
  have hK : Continuous K := continuous_pi fun a => continuous_pi fun b => hc a b
  obtain ⟨B,hB⟩ := isCompact_univ.exists_bound_of_continuousOn hK.continuousOn
  refine ⟨B,fun z i j => ?_⟩
  rw [← Real.norm_eq_abs]
  exact (norm_le_pi_norm _ j).trans ((norm_le_pi_norm _ i).trans (hB z (Set.mem_univ _)))

omit [∀ i, SecondCountableTopology (X i)] in
theorem partitions (hc : ∀ a b, Continuous (fun z => K z a b)) {δ : ℝ} (hδ : 0 < δ)
    (i : Fin (n+1)) : ∃ c : Cells (μ i), ∀ᵐ z ∂(others μ i).prod (μ i), ∀ a b,
    |K (insert X i z) a b - K (insert X i (z.1, c.rep (c.c z.2))) a b| ≤ δ := by
  let f := fun (x : X i) (y : Rest X i) => K (insert X i (y,x))
  have hf (a b) : Continuous (fun p : X i × Rest X i => f p.1 p.2 a b) :=
    (hc a b).comp ((continuous_insert i).comp continuous_swap)
  obtain ⟨m,c,rep,mc,hp,hpick,ho⟩ := CellCoercivity.partition (μ i) f hf hδ
  refine ⟨⟨m,c,rep,mc,hp,hpick⟩,?_⟩
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae ho] with z hz
  exact hz z.1

variable [CompleteSpace E] {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G]

/-- A coercivity step for a single fixed kernel. The measurements may
live in any real inner product space. -/
theorem at_kernel (d : Realization (Measure.pi μ) g)
    (hs : Supports active g) (stable : ∀ c : ∀ i, Cells (μ i), Stable c g)
    (hc : ∀ a b, Continuous (fun z => K z a b))
    (T : E →L[ℝ] G) (hinj : Function.Injective T)
    (pair : ∀ x y, inner ℝ (T x) (T y) =
      ∫ z, bilinear (K z) (g x z) (g y z) ∂Measure.pi μ)
    {γ₀ : ℝ} (hγ : 0 < γ₀) (slice : SliceGap μ g active K γ₀) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ x, γ * ‖x‖^2 ≤ ‖T x‖^2 := by
  let M := (8:ℝ) * ((n+1:ℕ):ℝ) * Fintype.card I
  let δ := γ₀/(M+1)
  have hm : 0 ≤ M := by unfold M; positivity
  have hδ : 0 < δ := by unfold δ; positivity
  have gap : M * δ ≤ γ₀ := by
    exact (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hδ.le).trans_eq
      (mul_div_cancel₀ _ (by positivity : M+1 ≠ 0))
  choose c ho using fun i => partitions (μ := μ) hc hδ i
  obtain ⟨B,hB⟩ := bounded hc
  refine CellCoercivity.from_general_cells (spaces c g) (n+1) T hinj
    (finite c g d (stable c)) hγ hδ.le gap ?_
  intro k _
  let i : Fin (n+1) := idx k
  have ds := d.pull (preserving μ i)
  refine {
    X := X i, Y := Rest X i, A := Fin (c i).count,
    μ := μ i, ν := others μ i, c := (c i).c, rep := (c i).rep,
    mc := (c i).mc, pos := (c i).pos, K := fun z => K (insert X i z), B := B,
    measurableK := fun a b => (hc a b).measurable.comp (insert X i).measurable
    bk := fun z => hB _, osc := ho i,
    g := fun x z => g x (insert X i z), sq := ds.sq, energy := ds.energy,
    pairing := ?_, low := projected c g d (stable c) k, sub := ds.sub, slices := ?_ }
  · intro x y
    exact (pair x y).trans ((preserving μ i).integral_comp'
      (fun z => bilinear (K z) (g x z) (g y z))).symm
  · intro x
    filter_upwards [slice i (x - (spaces c g k).starProjection x),
      inactive d hs i (c i) (projected c g d (stable c) k x)] with r hr ha
    exact hr ha

theorem uniform {S : Type*} [TopologicalSpace S] [CompactSpace S]
    (d : Realization (Measure.pi μ) g)
    (hs : Supports active g) (stable : ∀ c : ∀ i, Cells (μ i), Stable c g)
    (K : S → (∀ j, X j) → I → I → ℝ)
    (hc : ∀ a b, Continuous (fun p : S × (∀ j, X j) => K p.1 p.2 a b))
    {G : S → Type*} [∀ s, NormedAddCommGroup (G s)] [∀ s, InnerProductSpace ℝ (G s)]
    (T : ∀ s : S, E →L[ℝ] G s) (hinj : ∀ s, Function.Injective (T s))
    (pair : ∀ s x y, inner ℝ (T s x) (T s y) =
      ∫ z, bilinear (K s z) (g x z) (g y z) ∂Measure.pi μ)
    {γ₀ : ℝ} (hγ : 0 < γ₀) (slice : ∀ s, SliceGap μ g active (K s) γ₀) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ s x,
      γ * ‖x‖^2 ≤ ∫ z, quadratic (K s z) (g x z) ∂Measure.pi μ := by
  have hkc (s : S) (a b) : Continuous (fun z => K s z a b) :=
    (hc a b).comp (continuous_const.prodMk continuous_id)
  apply CellCoercivity.uniform _ _ d.sq d.energy K hc (fun s x =>
    continuous_integrable _ _ (hkc s) (d.sq x))
  intro s
  obtain ⟨γ,hpos,hbound⟩ := at_kernel d hs stable (hkc s) (T s) (hinj s) (pair s) hγ (slice s)
  refine ⟨γ,hpos,fun x => ?_⟩
  exact (hbound x).trans_eq ((real_inner_self_eq_norm_sq _).symm.trans (pair s x x))

end Topology
end Continuum
#print axioms Continuum.inactive
#print axioms Continuum.continuous_insert
#print axioms Continuum.bounded
#print axioms Continuum.partitions
#print axioms Continuum.at_kernel
#print axioms Continuum.uniform
