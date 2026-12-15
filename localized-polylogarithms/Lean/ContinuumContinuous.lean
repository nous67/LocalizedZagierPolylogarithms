import ContinuumDensity

/-!
# Continuous tests suffice for the solution-side pairing

Fix a pair of live components. Project to the coordinates in the union
of their supports. The unweighted upper bound gives absolute continuity
only on this projection, which is enough. Fubini produces an integrable
representative on the projected space that agrees pointwise after pullback.
-/
noncomputable section
open MeasureTheory Finset Filter
open Function (update)
open scoped Classical
namespace Continuum
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 200000

variable {I : Type} {k : ℕ} {X : Fin k → Type} [∀ i, MeasurableSpace (X i)]
    {μ : ∀ i, Measure (X i)} [∀ i, IsProbabilityMeasure (μ i)]
    {live : I → Prop} {dep : Fin k → I → Prop}
    {ν : Measure (∀ j, X j)}
    {f : (∀ j, X j) → I → ℝ} {K : (∀ j, X j) → I → I → ℝ}

namespace Projection

omit [∀ i, MeasurableSpace (X i)] in
theorem determined (U : Fin k → Prop) {φ : (∀ j, X j) → ℝ}
    (h : ∀ j, ¬U j → ∀ z t, φ (update z j t) = φ z) (z w : ∀ j, X j)
    (he : ∀ j, U j → z j = w j) : φ z = φ w := by
  suffices ∀ s : Finset (Fin k), ∀ y : ∀ j, X j, (∀ j, j ∉ s → y j = w j) →
      (∀ j, U j → y j = w j) → φ y = φ w by
    exact this univ z (by simp) he
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro y hy _
    rw [show y = w from funext fun i => hy i (notMem_empty _)]
  | @insert i s _ ih =>
    intro y hy hu
    have hx : φ (update y i (w i)) = φ y := by
      by_cases hi : U i
      · rw [← hu i hi, Function.update_eq_self]
      · exact h i hi _ _
    refine hx.symm.trans (ih _ ?_ ?_)
    · intro j hj
      by_cases he : j = i
      · subst j
        exact Function.update_self _ _ _
      · exact (Function.update_of_ne he _ _).trans (hy j (by simp [he,hj]))
    · intro j hj
      by_cases he : j = i
      · subst j
        exact Function.update_self _ _ _
      · exact (Function.update_of_ne he _ _).trans (hu j hj)

abbrev Sub (X : Fin k → Type) (U : Fin k → Prop) := ∀ i : Subtype U, X i

def proj (X : Fin k → Type) (U : Fin k → Prop) (z : ∀ j, X j) : Sub X U := fun i => z i

theorem factor (U : Fin k → Prop) {φ : (∀ j, X j) → ℝ}
    (h : ∀ j, ¬U j → ∀ z t, φ (update z j t) = φ z)
    (hm : AEStronglyMeasurable φ (Measure.pi μ)) {R : ℝ} (hb : ∀ z, |φ z| ≤ R) :
    ∃ ψ : Sub X U → ℝ, φ = ψ ∘ proj X U ∧
      Integrable ψ ((Measure.pi μ).map (proj X U)) ∧ ∀ y, |ψ y| ≤ R := by
  have hi : Integrable φ (Measure.pi μ) :=
    (integrable_const R).mono' hm (Eventually.of_forall fun z => by
      rw [Real.norm_eq_abs]; exact hb z)
  let e := MeasurableEquiv.piEquivPiSubtypeProd X U
  have hp := measurePreserving_piEquivPiSubtypeProd μ U
  have he : MeasurePreserving (proj X U) (Measure.pi μ)
      (Measure.pi fun i : Subtype U => μ i) := measurePreserving_fst.comp hp
  have ht := memLp_one_iff_integrable.mp
    ((memLp_one_iff_integrable.mpr hi).comp_measurePreserving hp.symm)
  obtain ⟨w,hw⟩ := ht.prod_left_ae.exists
  refine ⟨fun y => φ (e.symm (y,w)),?_,?_,fun y => hb _⟩
  · funext z
    apply determined U h
    intro i hi
    have eq := congrFun (congrArg Prod.fst (e.apply_symm_apply (proj X U z,w)))
      (⟨i,hi⟩ : Subtype U)
    exact eq.symm
  · rw [he.map_eq]
    exact hw

end Projection

variable [∀ i, MetricSpace (X i)] [∀ i, CompactSpace (X i)] [∀ i, BorelSpace (X i)]

def ContinuousTests (μ : ∀ i, Measure (X i)) (live : I → Prop) (dep : Fin k → I → Prop)
    (K : (∀ j, X j) → I → I → ℝ) (ν : Measure (∀ j, X j)) (f : (∀ j, X j) → I → ℝ) : Prop :=
  (∀ a, Continuous (fun z => f z a)) ∧
  ∀ a b, live a → live b → ∃ C : ℝ, ∀ φ : (∀ j, X j) → ℝ, Continuous φ →
    (∀ j, ¬dep j a → ¬dep j b → ∀ z t, φ (update z j t) = φ z) →
      ((0 ≤ φ) → (∫ z, φ z ∂ν) ≤ C * ∫ z, φ z ∂Measure.pi μ) ∧
      (∫ z, f z a * f z b * φ z ∂ν) = ∫ z, K z a b * φ z ∂Measure.pi μ

open Projection
variable [IsFiniteMeasure ν]

theorem ContinuousTests.cylinders (hc : ∀ a b, Continuous (fun z => K z a b))
    (h : ContinuousTests μ live dep K ν f) :
    CylinderTests μ live dep K ν id f := by
  intro a b ha hb φ hm hφ hs
  obtain ⟨R,hR⟩ := hφ
  obtain ⟨C,hcyl⟩ := h.2 a b ha hb
  let U := fun i => dep i a ∨ dep i b
  let p := proj X U
  have hp : Continuous p := continuous_pi fun i => continuous_apply i.val
  have hind (g : Sub X U → ℝ) (j : Fin k) (hj : ¬dep j a) (hj' : ¬dep j b)
      (z : ∀ j, X j) (t : X j) : (g ∘ p) (update z j t) = (g ∘ p) z := by
    refine congrArg g (funext fun i => Function.update_of_ne ?_ t z)
    intro he
    exact (show ¬U j from fun h => h.elim hj hj') (he ▸ i.property)
  have hv : ν.map p ≪ (Measure.pi μ).map p := by
    exact ac hp.measurable (C := C) fun g hg hn =>
      (hcyl _ (hg.comp hp) (hind g)).1 (fun z => hn _)
  obtain ⟨ψ,he,hi,hb'⟩ := factor U (fun j hj =>
    hs j (fun h => hj (Or.inl h)) (fun h => hj (Or.inr h))) hm hR
  have hi' : Integrable ψ (ν.map p) :=
    (integrable_const R).mono' (hi.aestronglyMeasurable.mono_ac hv)
      (Eventually.of_forall fun y => by rw [Real.norm_eq_abs]; exact hb' y)
  have hf := (h.1 a).mul (h.1 b)
  obtain ⟨A,hA⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuousOn
  obtain ⟨B,hB⟩ := isCompact_univ.exists_bound_of_continuousOn (hc a b).continuousOn
  rw [he]
  exact ⟨weighted (p := p) (ψ := ψ) (A := fun z => f z a * f z b) hp.measurable hf.aestronglyMeasurable (fun z => hA z (Set.mem_univ z)) hi',
    signed (p := p) (ψ := ψ) (A := fun z => f z a * f z b) (B := fun z => K z a b) hp.measurable hf.aestronglyMeasurable (hc a b).aestronglyMeasurable
      (fun z => hA z (Set.mem_univ z)) (fun z => hB z (Set.mem_univ z))
      (fun g hg => (hcyl _ (hg.comp hp) (hind g)).2) (hi'.add_measure hi)⟩

end Continuum
#print axioms Continuum.Projection.factor
#print axioms Continuum.ContinuousTests.cylinders
