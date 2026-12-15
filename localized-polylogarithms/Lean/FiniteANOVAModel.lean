import FiniteANOVAContinuum
import FiniteANOVAEnergy

/-!
# A model of the discrete restriction criterion

After the continuous estimate and a coordinatewise transport have been
chosen, only the equation weights, projections and sampled kernels are
needed to construct the finite model. The simultaneous lower estimate for
the entire centered space gives the quantitative conclusion as well.
-/
noncomputable section
open Finset Function MeasureTheory MarginalControl CellTransport
namespace FiniteANOVA
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 220000

variable {m n : ℕ} {J : Type} [Fintype J]
    {X : Fin m → Type} [∀ i, MeasurableSpace (X i)] (μ : ∀ i, Measure (X i))
    [∀ i, IsProbabilityMeasure (μ i)]
    {E S : Type} {f : E → (∀ i, X i) → Index J m n → ℝ}
    {K : S → (∀ i, X i) → Index J m n → Index J m n → ℝ}

def Lower (L : (∀ i, X i) → Index J m n → Index J m n → ℝ) (c : ℝ) : Prop :=
  ∀ v, Continuum.Centered μ (fun _ => True) (fun i b => i ∈ b.2.val) v →
    Integrable (fun z => quadratic (L z) (v z)) (Measure.pi μ) ∧
    c * (∫ z, sizeSq (v z) ∂Measure.pi μ) ≤ ∫ z, quadratic (L z) (v z) ∂Measure.pi μ

omit [∀ i, IsProbabilityMeasure (μ i)] in
theorem lower (tree : Continuum.Descends μ f K)
    (full : Continuum.Full μ (fun _ => True) (fun i b => i ∈ b.2.val) f) :
    ∃ c : ℝ, 0 < c ∧ ∀ s, Lower μ (K s) c := by
  obtain ⟨c,hc,hbound⟩ := Continuum.coercive tree
  refine ⟨c,hc,fun s v hv => ?_⟩
  obtain ⟨x,hx⟩ := full.onto _ hv
  have he : (fun z => quadratic (K s z) (f x z)) =ᵐ[Measure.pi μ]
      (fun z => quadratic (K s z) (v z)) :=
    hx.mono fun z h => congrArg (quadratic (K s z)) h
  refine ⟨(integrable μ tree s x).congr he, ?_⟩
  have hn : (fun z => sizeSq (f x z)) =ᵐ[Measure.pi μ] (fun z => sizeSq (v z)) :=
    hx.mono fun _ h => congrArg sizeSq h
  rw [← integral_congr_ae hn, ← integral_congr_ae he]
  exact hbound s x

variable {α : Fin m → Type*} [∀ i, Fintype (α i)]
    [∀ i, MeasurableSpace (α i)] [∀ i, MeasurableSingletonClass (α i)]

/-- Everything that depends on the reference law, kernel and transport,
before choosing the discrete equation weights or checking signed counts. -/
structure Prepared (L : (∀ i, X i) → Index J m n → Index J m n → ℝ)
    (d : ∀ i, α i → X i) (w : ∀ i, α i → ℝ) (ε : ℝ) where
  U : ∀ i, X i → α i
  hU : ∀ i, Measurable (U i)
  pos : ∀ y, 0 < ((Measure.pi μ).map (joint U)).real {y}
  hw : ∀ i a, 0 < w i a
  norm : ∀ i, ∑ a, w i a = 1
  hε : 0 ≤ ε
  B : ℝ
  nonneg : 0 ≤ B
  bound : ∀ z i j, |L z i j| ≤ B
  c : ℝ
  lower : Lower μ L c
  gap : Fintype.card (Index J m n) * (ε + ε + (B + ε) * ε) < c
  ratio : ∀ s (y : ∀ i, α i),
    |(∏ i ∈ s, w i (y i)) / ((Measure.pi μ).map (joint U)).real (cylinder s y) - 1| ≤ ε
  modulus : ∀ z, ∀ i j, |L z i j - L (fun k => d k (U k (z k))) i j| ≤ ε

namespace Prepared
variable {μ} {L : (∀ i, X i) → Index J m n → Index J m n → ℝ}
  {d : ∀ i, α i → X i} {w : ∀ i, α i → ℝ} {ε : ℝ}
  (q : Prepared μ L d w ε)
  {Y A : Type*} [Fintype A] [DecidableEq A]
  (π : Y → ∀ i, α i) (t : Y → J → ℝ)
  (W : (∀ i, α i) → ℝ) (F : (∀ i, α i) → J → ℝ)
  (hs : ∀ y, W y ≠ 0 → ∃ x, π x = y ∧ F y = t x)
  (p : Index J m n → Index J m n → (∀ i, α i) → A)
  (hp : ∀ b e, KernelAssembly.Freezes (p b e) (b.2.val ∪ e.2.val))
  (R : Index J m n → Index J m n → A → ℝ)
  (sample : ∀ i j y, R i j (p i j y) = L (fun k => d k (y k)) i j)

def data : KernelAssembly.Data (SymbolRows.small α n) π t (Supports (Fin m) n) A (Measure.pi μ) where
  T := joint q.U
  measurable := joint_measurable _ q.hU
  masses := q.pos
  m := fun y => ∏ i, w i (y i)
  positive := fun y => prod_pos fun i _ => q.hw i (y i)
  w := W
  F := F
  support := hs
  p := p
  R := R
  K := L
  c := q.c
  B := q.B
  e := ε
  ε := ε
  ω := ε
  hB := q.nonneg
  he := q.hε
  hε := q.hε
  hω := q.hε
  gap := q.gap
  bounded := fun i j y => (sample i j y).symm ▸ q.bound _ _ _
  ratio := fun i j => KernelAssembly.cylinder_ratio w q.norm _ q.ratio _ _ (hp i j)
  modulus := Filter.Eventually.of_forall fun z i j => by
    rw [sample]
    exact q.modulus z i j
  decompose := assemble (weights μ q.U) p _ _ L q.c (weights_total μ q.U q.hU) hp
    (fun g hg => q.lower _ (pull μ q.U q.hU hg))

theorem quantitative
    (h : (q.data π t W F hs p hp R sample).Count) (G : J → SymbolRows.small α n) :
    (q.c - Fintype.card (Index J m n) * (ε + ε + (q.B + ε) * ε)) / (1 + ε) *
        (∑ y, (∏ i, w i (y i)) * ∑ j, ((G j).val y)^2) ≤
      ∑ y, W y * (∑ j, F y j * (G j).val y)^2 := by
  obtain ⟨g,total,hg⟩ := family _ (weights_total μ q.U q.hU) G
  obtain ⟨hI,hL⟩ := q.lower _ (pull μ q.U q.hU hg)
  exact (q.data π t W F hs p hp R sample).quantitative h
    (KernelAssembly.full_ratio w _ q.ratio) G g total (factor _ p hp hg)
    (pull_energy μ q.U q.hU hg G total) hI hL

end Prepared
end FiniteANOVA

#print axioms FiniteANOVA.lower
#print axioms FiniteANOVA.Prepared.data
#print axioms FiniteANOVA.Prepared.quantitative
