import FiniteANOVA
import KernelAssembly

/-!
# From the finite decomposition to projected kernels

The weights for the decomposition can be the individual pushforwards of
any coordinatewise transport. The output requires no choice of a basis
of the component spaces. A pair of components factors through exactly
the code of the union of its two supports.
-/
noncomputable section
open Finset Function MeasureTheory MarginalControl CellTransport
namespace FiniteANOVA

abbrev Supports (I : Type*) (n : ℕ) := {s : Finset I // s.card ≤ n}

variable {I J A : Type*} [Fintype I] [DecidableEq I]
    {α : I → Type*} [∀ i, Fintype (α i)] {n : ℕ}
    (w : ∀ i, α i → ℝ)
    (p : (J × Supports I n) → (J × Supports I n) → (∀ i, α i) → A)

structure Pieces (g : (∀ i, α i) → (J × Supports I n) → ℝ) : Prop where
  dep : ∀ b y z, (∀ i ∈ b.2.val, y i = z i) → g y b = g z b
  centered : ∀ b i, i ∈ b.2.val → ∀ y, ∑ a, w i a * g (update y i a) b = 0

theorem family (hw : ∀ i, ∑ a, w i a = 1) (G : J → SymbolRows.small α n) :
    ∃ g : (∀ i, α i) → (J × Supports I n) → ℝ,
      (∀ y j, ∑ k, g y (j,k) = (G j).val y) ∧ Pieces w g := by
  choose f hf hd hc using fun j => decompose w hw (G j).val (G j).property
  exact ⟨fun y b => f b.1 y b.2, fun y j => hf j y,
    fun b => hd b.1 b.2, fun b => hc b.1 b.2⟩

omit [Fintype I] in
theorem factor (hp : ∀ b d, KernelAssembly.Freezes (p b d) (b.2.val ∪ d.2.val))
    {g : (∀ i, α i) → (J × Supports I n) → ℝ} (hg : Pieces w g) :
    ∀ b d, ∃ h : A → ℝ, ∀ y, g y b * g y d = h (p b d y) := by
  classical
  intro b d
  let r := fun y => g y b * g y d
  refine ⟨Function.extend (p b d) r 0, fun y => ?_⟩
  unfold Function.extend
  split
  · next hx =>
      have eq := (hp b d _ y).mp (Classical.choose_spec hx)
      exact congrArg₂ (· * ·)
        (hg.dep b _ _ (fun i hi => eq i (mem_union_left _ hi))).symm
        (hg.dep d _ _ (fun i hi => eq i (mem_union_right _ hi))).symm
  · next hx => exact (hx ⟨y,rfl⟩).elim

variable [Fintype J] {Z : Type*} [MeasurableSpace Z]
    (μ : Measure Z) (T : Z → ∀ i, α i)
    (K : Z → (J × Supports I n) → (J × Supports I n) → ℝ) (c : ℝ)

theorem assemble (hw : ∀ i, ∑ a, w i a = 1)
    (hp : ∀ b d, KernelAssembly.Freezes (p b d) (b.2.val ∪ d.2.val))
    (lower : ∀ g : (∀ i, α i) → (J × Supports I n) → ℝ, Pieces w g →
      Integrable (fun z => quadratic (K z) (g (T z))) μ ∧
      c * (∫ z, sizeSq (g (T z)) ∂μ) ≤ ∫ z, quadratic (K z) (g (T z)) ∂μ) :
    ∀ G : J → SymbolRows.small α n, ∃ g : (∀ i, α i) → (J × Supports I n) → ℝ,
      (∀ y j, ∑ k, g y (j,k) = (G j).val y) ∧
      (∀ i j, ∃ h : A → ℝ, ∀ y, g y i * g y j = h (p i j y)) ∧
      Integrable (fun z => quadratic (K z) (g (T z))) μ ∧
      c * (∫ z, sizeSq (g (T z)) ∂μ) ≤ ∫ z, quadratic (K z) (g (T z)) ∂μ := by
  intro G
  obtain ⟨g,gt,hg⟩ := family w hw G
  exact ⟨g,gt,factor w p hp hg, lower g hg⟩

section Pullback

variable {X : I → Type*} [∀ i, MeasurableSpace (X i)]
    [∀ i, MeasurableSpace (α i)] [∀ i, MeasurableSingletonClass (α i)]
    (m : ∀ i, Measure (X i)) [∀ i, IsProbabilityMeasure (m i)]
    (U : ∀ i, X i → α i) (hU : ∀ i, Measurable (U i))

def weights (i : I) (a : α i) := ((m i).map (U i)).real {a}

omit [Fintype I] [DecidableEq I] [Fintype J] [∀ i, IsProbabilityMeasure (m i)]
    [∀ i, MeasurableSpace (X i)] [∀ i, MeasurableSpace (α i)]
    [∀ i, MeasurableSingletonClass (α i)] [∀ i, Fintype (α i)] in
theorem joint_update [DecidableEq I] (z : ∀ i, X i) (i : I) (t : X i) :
    joint U (update z i t) = update (joint U z) i (U i t) := by
  funext j
  by_cases h : j = i
  · subst j; simp [joint]
  · simp [joint, update_of_ne h]

include hU

omit [Fintype I] [DecidableEq I] in
theorem weights_total (i : I) : ∑ a, weights m U i a = 1 := by
  simpa [weights, measureReal_def] using
    (MarginalControl.push (μ := m i) (U i) (hU i) (fun _ => 1)).symm

omit [Fintype I] [Fintype J] in
theorem pull_centered {g : (∀ i, α i) → (J × Supports I n) → ℝ}
    (hg : Pieces (weights m U) g) (b : J × Supports I n) (i : I)
    (hi : i ∈ b.2.val) (z : ∀ i, X i) :
    (∫ t, g (joint U (update z i t)) b ∂m i) = 0 := by
  simp_rw [joint_update]
  rw [MarginalControl.push (μ := m i) (U i) (hU i) (fun a => g (update (joint U z) i a) b)]
  exact hg.centered b i hi (joint U z)

omit [Fintype J] in
theorem pull_sq (g : (∀ i, α i) → (J × Supports I n) → ℝ) (b : J × Supports I n) :
    MemLp (fun z => g (joint U z) b) 2 (Measure.pi m) := by
  have h := MarginalControl.finite_pullback (μ := Measure.pi m)
    (joint U) (joint_measurable U hU) (fun y => g y b)
  exact (memLp_two_iff_integrable_sq h.aestronglyMeasurable).mpr
    (MarginalControl.finite_pullback _ (joint_measurable U hU) (fun y => (g y b)^2))

end Pullback
end FiniteANOVA

#print axioms FiniteANOVA.assemble
#print axioms FiniteANOVA.weights_total
#print axioms FiniteANOVA.pull_centered
#print axioms FiniteANOVA.pull_sq
