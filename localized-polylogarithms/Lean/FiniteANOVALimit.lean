import FiniteANOVAModel

/-!
# Preparing the comparison arbitrarily far along a weakly convergent family

The tolerance is chosen before the finite alphabets are inspected. It
depends on the continuous coercivity constant and kernel bound, and no
individual atom mass enters this choice.
-/
noncomputable section
open Finset Function MeasureTheory Filter CellTransport
open scoped Topology
namespace FiniteANOVA
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 240000

theorem choose_error (M : ℕ) (B : ℝ) {c : ℝ} (hc : 0 < c) :
    ∃ ε : ℝ, 0 < ε ∧ M * (ε + ε + (B + ε) * ε) < c := by
  have hf : Continuous (fun t : ℝ => (M:ℝ) * (t + t + (B + t) * t)) := by fun_prop
  have h : Tendsto (fun t : ℝ => (M:ℝ) * (t + t + (B + t) * t)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa using (hf.continuousWithinAt (x := 0) (s := Set.Ioi 0)).tendsto
  have hp : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
  exact (hp.and (h.eventually_lt_const hc)).exists

variable {m n : ℕ} {J : Type} [Fintype J] {X : Fin m → Type}
    [∀ i, MeasurableSpace (X i)] [∀ i, StandardBorelSpace (X i)]
    [∀ i, MetricSpace (X i)] [∀ i, CompactSpace (X i)] [∀ i, OpensMeasurableSpace (X i)]
    (μ : ∀ i, ProbabilityMeasure (X i)) [∀ i, NoAtoms (μ i : Measure (X i))]
    {E S : Type} {f : E → (∀ i, X i) → Index J m n → ℝ}
    {K : S → (∀ i, X i) → Index J m n → Index J m n → ℝ}

def SmallCells : Prop :=
  ∀ ρ : ℝ, 0 < ρ → ∃ (k : Fin m → ℕ) (c : ∀ i, X i → Fin (k i)),
    (∀ i j, MeasurableSet {z | c i z = j}) ∧
    (∀ i j, 0 < (μ i : Measure (X i)).real {z | c i z = j}) ∧
    (∀ i j, (μ i : Measure (X i)) (frontier {z | c i z = j}) = 0) ∧
    ∀ i z u, c i z = c i u → dist z u ≤ ρ

variable {H : Type*} {α : H → Fin m → Type*} [∀ t i, Fintype (α t i)]
    [∀ t i, MeasurableSpace (α t i)] [∀ t i, MeasurableSingletonClass (α t i)]
    {L : Filter H}

/-- The numerical tolerance and reference lower bound are both fixed
before the large-scale threshold in the sequence of finite products. -/
theorem eventually_prepared
    (tree : Continuum.Descends (fun i => (μ i : Measure (X i))) f K)
    (full : Continuum.Full (fun i => (μ i : Measure (X i)))
      (fun _ => True) (fun i b => i ∈ b.2.val) f)
    (s : S) (hK : ∀ i j, Continuous (fun z => K s z i j))
    (cells : SmallCells μ)
    (ν : H → ∀ i, ProbabilityMeasure (X i))
    (lim : ∀ i, Tendsto (fun t => ν t i) L (𝓝 (μ i)))
    (d : ∀ t i, α t i → X i)
    (inj : ∀ t i, Function.Injective (d t i))
    (supp : ∀ t i, ∀ᵐ z ∂(ν t i : Measure (X i)), z ∈ Set.range (d t i))
    (hw : ∀ t i a, 0 < (ν t i : Measure (X i)).real {d t i a}) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ t in L,
      Nonempty (Prepared (fun i => (μ i : Measure (X i))) (K s) (d t)
        (fun i a => (ν t i : Measure (X i)).real {d t i a}) ε) := by
  obtain ⟨γ,hγ,hl⟩ := lower _ tree full
  have hc : Continuous (K s) := continuous_pi fun i => continuous_pi fun j => hK i j
  obtain ⟨B,hb⟩ := isCompact_univ.exists_bound_of_continuousOn hc.continuousOn
  obtain ⟨ε,he,hgap⟩ := choose_error (Fintype.card (Index J m n)) (max 0 B) hγ
  refine ⟨ε,he,?_⟩
  obtain ⟨ρ,hρ,hmod⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous hc) ε he
  obtain ⟨k,c,hc',hp,hb',hd⟩ := cells (ρ/2) (half_pos hρ)
  filter_upwards [CellTransport.eventually_transport μ ν lim d inj supp hw c hc' hp hb' hd he]
    with t ht
  obtain ⟨U,hu,hdisp,_,hpos,hr⟩ := ht
  refine ⟨⟨U,hu,hpos,hw t,fun i => KernelAssembly.support_sum _ _ (inj t i) (supp t i),
    he.le, max 0 B, le_max_left _ _, ?_, γ, hl s, hgap, hr, ?_⟩⟩
  · intro z i j
    rw [← Real.norm_eq_abs]
    exact (norm_le_pi_norm _ j).trans ((norm_le_pi_norm _ i).trans
      ((hb z (Set.mem_univ _)).trans (le_max_right _ _)))
  · intro z i j
    let z' := fun k => d t k (U k (z k))
    have hzz : dist z z' ≤ ρ/2 := (dist_pi_le_iff (half_pos hρ).le).mpr
      (fun k => by rw [dist_comm]; exact hdisp k (z k))
    rw [← Real.dist_eq]
    exact (dist_le_pi_dist _ _ j).trans ((dist_le_pi_dist _ _ i).trans
      (hmod (lt_of_le_of_lt hzz (half_lt_self hρ))).le)

end FiniteANOVA
#print axioms FiniteANOVA.eventually_prepared
