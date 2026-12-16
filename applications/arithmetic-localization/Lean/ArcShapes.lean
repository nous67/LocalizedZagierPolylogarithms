import CenterBlocks
import TorusUnion

/-! Changing variables on denominator-dependent arcs. In particular the
sets of allowed offsets need not be one fixed box. -/
noncomputable section
open Finset NumberField
open scoped Classical
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 240000

namespace ArithmeticLocalization.Frequency
variable {F : Type} [Field F] [NumberField F]
    {I q : Ideal (𝓞 F)} {V : Finset (Ideal (𝓞 F))}

open WeightFive.FourierCount TorusCharacter TorusSum MeasureTheory Filter Topology

abbrev Space (F : Type) [Field F] [NumberField F] := Axis F → ℝ
abbrev Torus (F : Type) [Field F] [NumberField F] := UnitAddTorus (Axis F)

structure Arcs (F : Type) [Field F] [NumberField F] where
  V : Finset (Ideal (𝓞 F))
  ne : ∀ q ∈ V, q ≠ ⊥
  Y : ℝ
  A : Ideal (𝓞 F) → Set (Space F)

namespace Arcs
variable (a : Arcs F)

def piece (i : TorusUnion.Index a.ne) :=
  TorusBox.scaled (TorusUnion.point i) a.Y '' a.A i.1.val

def region := ⋃ i, a.piece i

def selected (b : Space F) := a.V.filter fun q => b ∈ a.A q

structure Regular : Prop where
  pos : 0 < a.Y
  compact : ∀ q ∈ a.V, IsCompact (a.A q)
  inside : ∀ q ∈ a.V, ∀ b ∈ a.A q, ∀ j, |b j| < a.Y/2
  separate : Pairwise fun i j => Disjoint (a.piece i) (a.piece j)

theorem compact_region (h : a.Regular) : IsCompact a.region :=
  isCompact_iUnion fun i => (h.compact _ i.1.property).image (TorusBox.continuous_scaled _ _)

def addUp (f : Torus F → ℂ) (b : Space F) :=
  ∑ i : TorusUnion.Index a.ne,
    (a.A i.1.val).indicator (fun y => f (TorusBox.scaled (TorusUnion.point i) a.Y y)) b

theorem sum_eq (f : Torus F → ℂ) (b : Space F) :
    a.addUp f b = ∑ q ∈ a.selected b, ∑ χ ∈ ArcCompare.exactSet q,
      f (TorusBox.scaled (if h : q ≠ ⊥ then center h χ else 0) a.Y b) := by
  rw [addUp, Fintype.sum_sigma, selected, sum_filter, ← sum_coe_sort a.V]
  refine sum_congr rfl fun q _ => ?_
  have hn := a.ne _ q.property
  by_cases hb : b ∈ a.A q.val
  · simp only [Set.indicator_of_mem hb, if_pos hb, dif_pos hn]
    exact (sum_coe_sort (finiteCenters hn) (fun θ => f (TorusBox.scaled θ a.Y b))).trans
      (TorusSum.sum hn (fun θ => f (TorusBox.scaled θ a.Y b))).symm
  · simp [hb]

theorem integral (h : a.Regular) (f : Torus F → ℂ) (hf : Continuous f) :
    Integrable (a.addUp f) ∧
    (a.Y ^ Fintype.card (Axis F)) • (∫ α in a.region, f α ∂prob (Axis F)) =
      ∫ b, a.addUp f b := by
  have hi : Integrable f (prob (Axis F)) :=
    hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hm (i : TorusUnion.Index a.ne) : MeasurableSet (a.piece i) :=
    ((h.compact _ i.1.property).image (TorusBox.continuous_scaled _ _)).measurableSet
  have hh (i : TorusUnion.Index a.ne) (_ : i ∈ univ) : Integrable
      ((a.A i.1.val).indicator (fun b => f (TorusBox.scaled (TorusUnion.point i) a.Y b))) :=
    ((hf.comp (TorusBox.continuous_scaled _ _)).continuousOn.integrableOn_compact
      (h.compact _ i.1.property)).integrable_indicator (h.compact _ i.1.property).measurableSet
  refine ⟨integrable_finset_sum _ hh,?_⟩
  rw [region, integral_iUnion_fintype hm h.separate (fun _ => hi.integrableOn), Finset.smul_sum]
  unfold addUp
  rw [integral_finset_sum _ hh]
  refine sum_congr rfl fun i _ => ?_
  rw [integral_indicator (h.compact _ i.1.property).measurableSet]
  exact TorusBox.integral_scaled _ h.pos (h.compact _ i.1.property).measurableSet
    (h.inside _ i.1.property) f hf

end Arcs
end ArithmeticLocalization.Frequency
#print axioms ArithmeticLocalization.Frequency.Arcs.integral
#print axioms ArithmeticLocalization.Frequency.Arcs.sum_eq
