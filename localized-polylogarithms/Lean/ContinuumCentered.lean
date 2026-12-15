import ContinuumDescent

/-!
# Centered components under freezing

The mask `live` keeps unused component slots at zero. A live slot is centered in
each variable in its support and independent of each variable outside its support.
When a coordinate is frozen in an averaging residual, the child keeps precisely
the live slots whose support contained that coordinate. Conditional means in the
other variables still vanish, and the child can represent the resulting field.
-/
noncomputable section
open MeasureTheory Finset Filter MarginalControl CellCoercivity
open Function (update)
namespace Continuum
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 220000

variable {n : ℕ} {I E : Type} [Fintype I]

/-- A centered tuple with prescribed coordinate supports. Independence uses
representatives. Centering and padding are assertions modulo null sets. -/
structure Centered {X : Fin n → Type} [∀ i, MeasurableSpace (X i)]
    (μ : ∀ i, Measure (X i)) (live : I → Prop) (dep : Fin n → I → Prop)
    (v : (∀ j, X j) → I → ℝ) : Prop where
  sq : ∀ a, MemLp (fun z => v z a) 2 (Measure.pi μ)
  pad : ∀ᵐ z ∂Measure.pi μ, ∀ a, ¬live a → v z a = 0
  free : ∀ j a, ¬dep j a → ∀ z t, v (update z j t) a = v z a
  centered : ∀ j a, dep j a → ∀ᵐ z ∂Measure.pi μ, (∫ t, v (update z j t) a ∂μ j) = 0

/-- Coordinates for the full space of centered components, allowing
different choices of representatives at different nodes. -/
structure Full {X : Fin n → Type} [∀ i, MeasurableSpace (X i)]
    (μ : ∀ i, Measure (X i)) (live : I → Prop) (dep : Fin n → I → Prop)
    (g : E → (∀ j, X j) → I → ℝ) : Prop where
  lift : ∀ x, Centered μ live dep (g x)
  onto : ∀ v, Centered μ live dep v → ∃ x, ∀ᵐ z ∂Measure.pi μ, g x z = v z

section
variable {X : Fin (n+1) → Type} [∀ i, MeasurableSpace (X i)]
    {μ : ∀ i, Measure (X i)} [∀ i, IsProbabilityMeasure (μ i)]
    {live : I → Prop} {dep : Fin (n+1) → I → Prop}
    {v : (∀ j, X j) → I → ℝ} {g : E → (∀ j, X j) → I → ℝ}

omit [Fintype I] [∀ i, IsProbabilityMeasure (μ i)] in
theorem Full.supports (d : Full μ live dep g) : Supports dep g := by
  intro i a ha x y u w
  have he := (d.lift x).free i a ha (insert X i (y,w)) u
  simpa only [insert_apply, Fin.update_insertNth] using he

omit [Fintype I] in
theorem freeze_ae {p : (∀ j, X j) → Prop} (h : ∀ᵐ z ∂Measure.pi μ, p z) (i : Fin (n+1)) :
    ∀ᵐ r ∂μ i, ∀ᵐ y ∂others μ i, p (insert X i (y,r)) := by
  exact Measure.ae_ae_of_ae_prod (p := fun z : X i × Rest X i => p (insert X i z.swap))
    (Measure.measurePreserving_swap.quasiMeasurePreserving.ae
      ((preserving μ i).quasiMeasurePreserving.ae h))

theorem Centered.freeze (h : Centered μ live dep v) (i : Fin (n+1)) :
    ∀ᵐ r ∂μ i,
      (∀ᵐ y ∂others μ i, ∀ a, ¬dep i a → v (insert X i (y,r)) a = 0) →
      Centered (fun j => μ (i.succAbove j)) (fun a => live a ∧ dep i a)
        (fun j => dep (i.succAbove j)) (fun y => v (insert X i (y,r))) := by
  have hs : ∀ᵐ r ∂μ i, ∀ a, MemLp (fun y => v (insert X i (y,r)) a) 2 (others μ i) := by
    apply ae_all_iff.mpr
    intro a
    have hl := (h.sq a).comp_measurePreserving (preserving μ i)
    filter_upwards [(hl.integrable (by norm_num)).prod_left_ae, hl.integrable_sq.prod_left_ae]
      with r h₁ h₂
    exact (memLp_two_iff_integrable_sq h₁.aestronglyMeasurable).mpr h₂
  have hc : ∀ᵐ r ∂μ i, ∀ j a, dep (i.succAbove j) a →
      ∀ᵐ y ∂others μ i,
        (∫ t, v (insert X i (update y j t,r)) a ∂μ (i.succAbove j)) = 0 := by
    refine ae_all_iff.mpr fun j => ae_all_iff.mpr fun a => ?_
    by_cases hj : dep (i.succAbove j) a
    · filter_upwards [freeze_ae (h.centered _ a hj) i] with r hr _
      simpa only [insert_apply, Fin.insertNth_update] using hr
    · exact Eventually.of_forall fun _ he => False.elim (hj he)
  filter_upwards [hs,freeze_ae h.pad i,hc] with r hr hp hm hz
  refine ⟨hr,?_,?_,hm⟩
  · filter_upwards [hp,hz] with y hy hy' a ha
    by_cases h₀ : live a
    · exact hy' a (fun h₁ => ha ⟨h₀,h₁⟩)
    · exact hy a h₀
  · intro j a hj y t
    simp only [insert_apply, Fin.insertNth_update]
    exact h.free _ a hj _ _

theorem Full.slice (d : Full μ live dep g) (i : Fin (n+1)) {F : Type}
    {f : F → Rest X i → I → ℝ} (h : Full (fun j => μ (i.succAbove j))
      (fun a => live a ∧ dep i a) (fun j => dep (i.succAbove j)) f) (x : E) :
    ∀ᵐ r ∂μ i,
      (∀ᵐ y ∂others μ i, ∀ a, ¬dep i a → g x (insert X i (y,r)) a = 0) →
      ∃ u, ∀ᵐ y ∂others μ i, f u y = g x (insert X i (y,r)) := by
  filter_upwards [(d.lift x).freeze i] with r hr ha
  exact h.onto _ (hr ha)
end
end Continuum
#print axioms Continuum.Full.supports
#print axioms Continuum.Centered.freeze
#print axioms Continuum.Full.slice
