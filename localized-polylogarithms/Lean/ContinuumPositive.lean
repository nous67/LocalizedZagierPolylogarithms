import ContinuumFrozen

noncomputable section
open MeasureTheory Finset Filter MarginalControl CellCoercivity
namespace Continuum
set_option maxHeartbeats 850000
set_option synthInstance.maxHeartbeats 240000

variable {I : Type} [Fintype I] {n : ℕ} {X : Fin n → Type} [∀ i, MeasurableSpace (X i)]
    {μ : ∀ i, Measure (X i)} {live : I → Prop} {dep : Fin n → I → Prop}
    {S : Type} {K : S → (∀ j, X j) → I → I → ℝ}

open Canonical
attribute [local instance] Measurement.ng Measurement.ip

variable [ip : ∀ i, IsProbabilityMeasure (μ i)] [tx : ∀ i, TopologicalSpace (X i)]
    [cx : ∀ i, CompactSpace (X i)] [sx : ∀ i, SecondCountableTopology (X i)]
    [ox : ∀ i, OpensMeasurableSpace (X i)] [ts : TopologicalSpace S]
    (hc : ∀ a b, Continuous (fun p : S × (∀ j, X j) => K p.1 p.2 a b))
    (hs : ∀ s z a b, K s z b a = K s z a b)

include hc hs

theorem Strict.model (h : Strict μ live dep K) :
    Nonempty (Model μ (Canonical.field μ live dep) K) := by
  have hpos (s : S) (x : Canonical.space μ live dep) (hx : x ≠ 0) :
      0 < ∫ z, quadratic (K s z) (Canonical.field μ live dep x z) ∂Measure.pi μ := by
    apply h s _ (centered μ live dep x)
    rw [(realization μ live dep).energy]
    exact sq_pos_of_pos (norm_pos_iff.mpr hx)
  let m := fun s => Classical.choice (form_exists (realization μ live dep) (K s)
    (fun a b => (hc a b).comp (continuous_const.prodMk continuous_id)) (hs s) (hpos s))
  exact ⟨{
    field := realization μ live dep
    cont := hc
    G := fun s => (m s).G
    T := fun s => (m s).T
    inj := fun s => (m s).injective
    pair := fun s => (m s).pairing }⟩

variable [cs : CompactSpace S]

theorem Frozen.tree (h : Frozen μ live dep K) :
    Tree μ live dep (Canonical.field μ live dep) K := by
  induction h generalizing ip tx cx sx ox ts cs with
  | @leaf n X m μ live dep S K h he =>
    exact .leaf (Classical.choice (h.model hc hs)) (Canonical.full _ _ _) he
  | @step n X m μ live dep S K h child ih =>
    refine .step (Classical.choice (h.model hc hs)) (Canonical.full _ _ _)
      (fun i => Canonical.field (fun j => μ (i.succAbove j))
        (fun a => live a ∧ dep i a) (fun j => dep (i.succAbove j))) ?_
    intro i
    refine ih i ?_ ?_
    · intro a b
      exact (hc a b).comp
        ((continuous_fst.comp continuous_fst).prodMk ((continuous_insert i).comp
          (continuous_snd.prodMk (continuous_snd.comp continuous_fst))))
    · exact fun p y => hs _ _

theorem Frozen.coercive (h : Frozen μ live dep K) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ s v, Centered μ live dep v →
      γ * (∫ z, sizeSq (v z) ∂Measure.pi μ) ≤
        ∫ z, quadratic (K s z) (v z) ∂Measure.pi μ := by
  obtain ⟨γ,hγ,hg⟩ := (h.tree hc hs).coercive
  refine ⟨γ,hγ,?_⟩
  intro s v hv
  obtain ⟨x,hx⟩ := (Canonical.full _ _ _).onto v hv
  have he := hg s x
  have h₁ := integral_congr_ae (hx.mono fun _ hh => congrArg sizeSq hh)
  have h₂ := integral_congr_ae (hx.mono fun z hh => congrArg (quadratic (K s z)) hh)
  rw [h₁,h₂] at he
  exact he
end Continuum
#print axioms Continuum.Strict.model
#print axioms Continuum.Frozen.tree
#print axioms Continuum.Frozen.coercive
