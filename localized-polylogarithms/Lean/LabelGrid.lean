import BoxLoss

/-!
# One-label rectangular partition with diameter and cardinality bounds

The cell containing a point on the upper edge is retained, also when
the box side is a multiple of the mesh. The approximation theorem uses
actual sample points, so a weight need not be defined on the whole cube.
-/

noncomputable section
namespace LabelGrid
open Set
variable {J Ω Ξ : Type*} {R η : ℝ}

abbrev Code (J : Type*) (R η : ℝ) := J → Fin (⌊2*R/η⌋₊ + 1)

theorem card_code (J : Type*) [Fintype J] [DecidableEq J] (R η : ℝ) :
    Fintype.card (Code J R η) = (⌊2*R/η⌋₊+1)^Fintype.card J := by
  simp [Code]

def lower (k : Code J R η) : J → ℝ := fun j => -R + (k j).val * η

def upper (k : Code J R η) : J → ℝ := fun j => lower k j + η

def interval (k : Code J R η) (j : J) : Set ℝ := Ico (lower k j) (upper k j)

def region (k : Code J R η) : Set (J → ℝ) := Set.univ.pi (interval k)

theorem mem_region (k : Code J R η) (y : J → ℝ) :
    y ∈ region k ↔ ∀ j, y j ∈ interval k j := mem_univ_pi

theorem rectangle (k : Code J R η) : BoxLoss.Rectangle (region k) (lower k) (upper k) := by
  constructor
  · exact fun y hy => ⟨fun i => ((mem_region k y).mp hy i).1,
      fun i => ((mem_region k y).mp hy i).2.le⟩
  · intro y hy
    exact (mem_region k y).mpr fun i => ⟨(mem_univ_pi.mp hy i).1.le, (mem_univ_pi.mp hy i).2⟩

theorem measurable [Fintype J] (k : Code J R η) : MeasurableSet (region k) :=
  MeasurableSet.univ_pi fun _ => measurableSet_Ico

theorem connected (k : Code J R η) (j : J) : (interval k j).OrdConnected :=
  ordConnected_Ico

variable (z : Ω → J → ℝ) (hη : 0 < η) (hz : ∀ ω j, |z ω j| ≤ R)

def index (ω : Ω) : Code J R η := fun j =>
  ⟨⌊(z ω j + R)/η⌋₊,Nat.lt_succ_of_le (Nat.floor_mono
    (div_le_div_of_nonneg_right (by linarith only [(abs_le.mp (hz ω j)).2]) hη.le))⟩

theorem mem_iff (ω : Ω) (k : Code J R η) :
    z ω ∈ region k ↔ index z hη hz ω = k := by
  rw [mem_region, funext_iff]
  apply forall_congr'
  intro j
  have hp : 0 ≤ (z ω j + R)/η :=
    div_nonneg (by linarith only [(abs_le.mp (hz ω j)).1]) hη.le
  rw [Fin.ext_iff]
  change -R + (k j).val * η ≤ z ω j ∧ z ω j < -R + (k j).val * η + η ↔
    ⌊(z ω j + R)/η⌋₊ = (k j).val
  rw [Nat.floor_eq_iff hp, le_div_iff₀ hη, div_lt_iff₀ hη]
  constructor <;> rintro ⟨a,b⟩ <;> constructor <;> linarith only [a,b]

theorem index_eq (ω : Ω) (k : Code J R η) :
    index z hη hz ω = k ↔ ∀ j, z ω j ∈ interval k j :=
  (mem_iff z hη hz ω k).symm.trans (mem_region k (z ω))

include hη hz in
theorem unique (ω : Ω) : ∃! k : Code J R η, z ω ∈ region k :=
  ⟨index z hη hz ω,(mem_iff z hη hz ω _).mpr rfl,fun k h => ((mem_iff z hη hz ω k).mp h).symm⟩

variable [Fintype J]

theorem near (ω : Ω) : dist (z ω) (lower (index z hη hz ω)) ≤ η := by
  let k := index z hη hz ω
  have h : z ω ∈ region k := (mem_iff z hη hz ω _).mpr rfl
  exact BoxLoss.diameter (lower k) hη.le h
    (mem_univ_pi.mpr fun _ => ⟨le_rfl, lt_add_of_pos_right _ hη⟩)

theorem diam (ω ν : Ω) (he : index z hη hz ω = index z hη hz ν) :
    dist (z ω) (z ν) ≤ η :=
  BoxLoss.diameter (lower (index z hη hz ν)) hη.le
    ((mem_iff z hη hz ω _).mpr he) ((mem_iff z hη hz ν _).mpr rfl)

/-- Freeze only the first label in the weight. Empty cells may be
assigned value zero, and all other cells use original sample values. -/
theorem approximate (w : Ω × Ξ → ℂ) {L : ℝ} (hL : 0 ≤ L)
    (hw : ∀ v, ‖w v‖ ≤ 1)
    (hlip : ∀ ω ν ξ, ‖w (ω,ξ) - w (ν,ξ)‖ ≤ L * dist (z ω) (z ν)) :
    ∃ f : Code J R η → Ξ → ℂ, (∀ k ξ, ‖f k ξ‖ ≤ 1) ∧
      ∀ v : Ω × Ξ, ‖w v - f (index z hη hz v.1) v.2‖ ≤ L * η := by
  classical
  let g := index z hη hz
  let f : Code J R η → Ξ → ℂ := fun k ξ =>
    if h : ∃ ω, g ω = k then w (h.choose,ξ) else 0
  refine ⟨f,?_,?_⟩
  · intro k ξ
    unfold f
    split
    · exact hw _
    · simp
  · rintro ⟨ω,ξ⟩
    have h : ∃ ν, g ν = g ω := ⟨ω,rfl⟩
    change ‖w (ω,ξ) - f (g ω) ξ‖ ≤ _
    rw [show f (g ω) ξ = w (h.choose,ξ) from dif_pos h]
    exact (hlip ω h.choose ξ).trans (mul_le_mul_of_nonneg_left
      (diam z hη hz ω h.choose h.choose_spec.symm) hL)

end LabelGrid
#print axioms LabelGrid.card_code
#print axioms LabelGrid.rectangle
#print axioms LabelGrid.measurable
#print axioms LabelGrid.connected
#print axioms LabelGrid.mem_iff
#print axioms LabelGrid.index_eq
#print axioms LabelGrid.unique
#print axioms LabelGrid.near
#print axioms LabelGrid.diam
#print axioms LabelGrid.approximate
