import SliceTopCoordinates
import PeriodRegularityPlaces
import DirectBox

/-!
# The number-field indices for local comparison

One row of PeriodCriterion.Index is constant. Each remaining row gives
a distinct pair of an infinite place and a weight between 2 and i+2.
The real infinite places occur only at odd weights.
-/
noncomputable section
open NumberField NumberField.InfinitePlace PeriodCriterion
open scoped Classical
namespace SlicePeriods
set_option maxHeartbeats 2800000
set_option synthInstance.maxHeartbeats 220000

variable (F : Type) [Field F] (i : ℕ)
abbrev Axis := SliceTop.Axis (DirectBox.RPlace F) (DirectBox.CPlace F)
abbrev Places := DirectBox.RPlace F ⊕ DirectBox.CPlace F
abbrev Rows := ((m : Fin i) × Place F (m.val+2)) ⊕ Place F (i+2)

def classify (σ : InfinitePlace F) : Places F :=
  if h : σ.IsReal then .inl ⟨σ,h⟩ else .inr ⟨σ,not_isReal_iff_isComplex.mp h⟩

def underlying : Places F → InfinitePlace F := Sum.elim Subtype.val Subtype.val

theorem underlying_classify (σ : InfinitePlace F) : underlying F (classify F σ) = σ := by
  unfold classify
  split <;> rfl

theorem classify_injective : Function.Injective (classify F) :=
  Function.LeftInverse.injective (g := underlying F) (underlying_classify F)

theorem classify_odd {n : ℕ} (σ : Place F n)
    (h : (SliceTop.place (classify F σ.val)).other = none) : Odd n := by
  apply Nat.not_even_iff_odd.mp
  intro he
  have hn := not_isReal_iff_isComplex.mpr (σ.property he)
  simp [classify,hn,SliceTop.place] at h

def row : Rows F i → Index F i
  | .inl a => .inl (some a)
  | .inr a => .inr a

def atPlace : Rows F i → Places F
  | .inl ⟨_,σ⟩ => classify F σ.val
  | .inr σ => classify F σ.val

def weight : Rows F i → Fin (i+1)
  | .inl ⟨m,_⟩ => m.castSucc
  | .inr _ => Fin.last i

theorem row_odd (j : Rows F i) :
    (SliceTop.place (atPlace F i j)).other = none → Odd ((weight F i j).val + 2) := by
  rcases j with ⟨m,σ⟩|σ <;> exact classify_odd F σ

theorem row_injective : Function.Injective (fun j => (atPlace F i j,weight F i j)) := by
  rintro (⟨m,σ⟩|σ) (⟨n,τ⟩|τ) h
  · have hm : m = n := Fin.castSucc_injective i (congrArg Prod.snd h)
    subst n
    have hs : σ = τ := Subtype.ext (classify_injective F (congrArg Prod.fst h))
    rw [hs]
  · have hm : m.val = i := congrArg Fin.val (congrArg Prod.snd h)
    exact (m.isLt.ne hm).elim
  · have hn : i = n.val := congrArg Fin.val (congrArg Prod.snd h)
    exact (n.isLt.ne hn.symm).elim
  · exact congrArg Sum.inr (Subtype.ext (classify_injective F (congrArg Prod.fst h)))

def args (y : Axis F → ℝ) (σ : InfinitePlace F) :=
  SliceTop.splitTotal y (SliceTop.place (classify F σ)).main

theorem row_value (y : Axis F → ℝ) (j : Rows F i) :
    archValue F i (row F i j) (args F y) =
      zagier ((weight F i j).val+2) (SliceTop.splitTotal y (SliceTop.place (atPlace F i j)).main) := by
  rcases j with ⟨m,σ⟩|σ <;> rfl

theorem row_cases (j : Index F i) : j = .inl none ∨ ∃ k, row F i k = j := by
  rcases j with (_|u)|v
  · exact Or.inl rfl
  · exact Or.inr ⟨.inl u,rfl⟩
  · exact Or.inr ⟨.inr v,rfl⟩

variable [NumberField F]

theorem row_sum (f : Index F i → ℂ) :
    ∑ j, f j = f (.inl none) + ∑ j, f (row F i j) := by
  rw [Fintype.sum_sum_type,Fintype.sum_option,Fintype.sum_sum_type,add_assoc]
  rfl

end SlicePeriods
#print axioms SlicePeriods.row_injective
#print axioms SlicePeriods.row_odd
#print axioms SlicePeriods.row_sum
