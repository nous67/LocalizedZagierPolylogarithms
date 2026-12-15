import ContinuumPositive

/-!
# One coercivity constant throughout the frozen tree

The bound holds simultaneously at all depths, including every possible
frozen value. At a given node the parameter includes all the previously
frozen values. Only the finite list of possible next coordinates needs a
minimum.
-/
noncomputable section
open MeasureTheory Finset Filter MarginalControl CellCoercivity
namespace Continuum
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 240000

variable {I : Type} [Fintype I] {n : ℕ} {X : Fin n → Type} [∀ i, MeasurableSpace (X i)]
    {μ : ∀ i, Measure (X i)} {live : I → Prop} {dep : Fin n → I → Prop}
    {S : Type} {K : S → (∀ j, X j) → I → I → ℝ} {γ δ : ℝ}

def Lower (γ : ℝ) (μ : ∀ i, Measure (X i)) (live : I → Prop) (dep : Fin n → I → Prop)
    (K : S → (∀ j, X j) → I → I → ℝ) : Prop :=
  ∀ s v, Centered μ live dep v →
    γ * (∫ z, sizeSq (v z) ∂Measure.pi μ) ≤ ∫ z, quadratic (K s z) (v z) ∂Measure.pi μ

theorem Lower.weaken (h : Lower γ μ live dep K) (hle : δ ≤ γ) : Lower δ μ live dep K := by
  intro s v hv
  exact (mul_le_mul_of_nonneg_right hle
    (integral_nonneg fun _ => sum_nonneg fun _ _ => sq_nonneg _)).trans (h s v hv)

inductive UniformTree {I : Type} [Fintype I] (γ : ℝ) : {n : ℕ} → {X : Fin n → Type} →
    [∀ i, MeasurableSpace (X i)] → (μ : ∀ i, Measure (X i)) →
    (live : I → Prop) → (dep : Fin n → I → Prop) →
    {S : Type} → (K : S → (∀ j, X j) → I → I → ℝ) → Prop where
  | leaf {n : ℕ} {X : Fin n → Type} [∀ i, MeasurableSpace (X i)]
      {μ : ∀ i, Measure (X i)} {live : I → Prop} {dep : Fin n → I → Prop}
      {S : Type} {K : S → (∀ j, X j) → I → I → ℝ}
      (lower : Lower γ μ live dep K) (empty : ∀ a, live a → ∀ i, ¬dep i a) :
      UniformTree γ μ live dep K
  | step {n : ℕ} {X : Fin (n+1) → Type} [∀ i, MeasurableSpace (X i)]
      {μ : ∀ i, Measure (X i)} {live : I → Prop} {dep : Fin (n+1) → I → Prop}
      {S : Type} {K : S → (∀ j, X j) → I → I → ℝ}
      (lower : Lower γ μ live dep K)
      (child : ∀ i, UniformTree γ (fun j => μ (i.succAbove j))
        (fun a => live a ∧ dep i a) (fun j => dep (i.succAbove j))
        (fun (p : S × X i) y => K p.1 (insert X i (y,p.2)))) :
      UniformTree γ μ live dep K

theorem UniformTree.weaken (h : UniformTree γ μ live dep K) (hle : δ ≤ γ) :
    UniformTree δ μ live dep K := by
  induction h with
  | leaf h he => exact .leaf (h.weaken hle) he
  | step h _ ih => exact .step (h.weaken hle) ih

theorem UniformTree.lower (h : UniformTree γ μ live dep K) : Lower γ μ live dep K := by
  cases h with
  | leaf h _ => exact h
  | step h _ => exact h

variable [ip : ∀ i, IsProbabilityMeasure (μ i)] [tx : ∀ i, TopologicalSpace (X i)]
    [cx : ∀ i, CompactSpace (X i)] [sx : ∀ i, SecondCountableTopology (X i)]
    [ox : ∀ i, OpensMeasurableSpace (X i)] [ts : TopologicalSpace S] [cs : CompactSpace S]
    (hc : ∀ a b, Continuous (fun p : S × (∀ j, X j) => K p.1 p.2 a b))
    (hs : ∀ s z a b, K s z b a = K s z a b)

include hc hs

theorem Frozen.uniform (h : Frozen μ live dep K) :
    ∃ γ : ℝ, 0 < γ ∧ UniformTree γ μ live dep K := by
  induction h generalizing ip tx cx sx ox ts cs with
  | leaf h he =>
    obtain ⟨γ,hp,hg⟩ := Frozen.coercive hc hs (.leaf h he)
    exact ⟨γ,hp,.leaf hg he⟩
  | @step n X m μ live dep S K h child ih =>
    obtain ⟨γ,hp,hg⟩ := Frozen.coercive hc hs (.step h child)
    have hroot : Lower γ μ live dep K := hg
    have hh (i : Fin (n+1)) : ∃ b : ℝ, 0 < b ∧ UniformTree b (fun j => μ (i.succAbove j))
        (fun a => live a ∧ dep i a) (fun j => dep (i.succAbove j))
        (fun (p : S × X i) y => K p.1 (insert X i (y,p.2))) := by
      refine ih i ?_ ?_
      · intro a b
        exact (hc a b).comp
          ((continuous_fst.comp continuous_fst).prodMk ((continuous_insert i).comp
            (continuous_snd.prodMk (continuous_snd.comp continuous_fst))))
      · exact fun p y => hs _ _
    choose b hb hl using hh
    obtain ⟨i₀,_,hmin⟩ := Finset.exists_min_image Finset.univ b Finset.univ_nonempty
    refine ⟨min γ (b i₀),lt_min hp (hb i₀),.step (hroot.weaken (min_le_left _ _)) ?_⟩
    exact fun i => (hl i).weaken ((min_le_right _ _).trans (hmin i (mem_univ i)))

end Continuum
#print axioms Continuum.UniformTree.lower
#print axioms Continuum.Frozen.uniform
