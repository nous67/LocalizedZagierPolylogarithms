import ZagierBoundary
import ZagierSelect
import ZagierComparison

/-!
# Full rank on the integral recursion

A top period functional vanishing on all integral cycles factors through
the integral boundary. Each such boundary functional has an expansion
using only lower rows and small-coordinate functions. Finite restriction
therefore forces every coefficient of the top functional to vanish.
-/
noncomputable section
open Finset NumberField Module PeriodCriterion
open scoped Classical TensorProduct
namespace ZagierIntegral
open ZagierLabels
set_option maxHeartbeats 4400000
set_option synthInstance.maxHeartbeats 310000
set_option maxRecDepth 3400
variable (F : Type) [Field F] [NumberField F] (v : Values F) (i : ℕ)
  {I X : Type} [Fintype I] [Fintype X] {α : I → Type} [∀ j, Fintype (α j)]
  (pr : X → ∀ l, α l) (a : X → F)

omit [Fintype I] [Fintype X] [∀ j, Fintype (α j)] in
theorem unique_top (res : RestrictionRank.Restriction (SymbolRows.small α (i+2)) pr (tests F i a))
    (t : ∀ l, α l) (L : Dual ℝ (Reg F i))
    (h : Rep pr (coeffs F i a) (i+2) (fun x => L (periods F (i+2) (a x)))) : L = 0 := by
  obtain ⟨H,hH,he⟩ := h
  dsimp only at he
  let b := Pi.basisFun ℝ (Place F (i+2))
  let g : PeriodCriterion.Index F i → SymbolRows.small α (i+2) :=
    Sum.elim (fun j => ⟨H j,hH j⟩)
      (fun σ => ⟨fun _ => -L (b σ),SymbolRows.constant _ _ _⟩)
  have hg : g = 0 := by
    apply res
    intro x
    rw [Fintype.sum_sum_type]
    change (∑ j, coeffs F i a x j * H j (pr x)) +
      (∑ j, periods F (i+2) (a x) j * -L (b j)) = 0
    rw [← he x,dual_eval L (periods F (i+2) (a x))]
    simp only [b,mul_neg,sum_neg_distrib,add_neg_cancel]
  apply b.ext
  intro σ
  have hz : -L (b σ) = 0 := congrFun (congrArg Subtype.val (congrFun hg (.inr σ))) t
  exact neg_eq_zero.mp hz

variable (ha : ∀ x, a x ≠ 0 ∧ a x ≠ 1)
    (hv : ∀ j, j ≤ i → ∀ x, v j (a x) = periods F (j+2) (a x))
    (hq : ∃ (c : Additive Fˣ) (u : ∀ l, α l → Additive Fˣ),
      ∀ x, logZ F (1-a x) = c + ∑ l, u l (pr x l))
    (hp : ∃ (c : Additive Fˣ) (u : ∀ l, α l → Additive Fˣ),
      ∀ x, logZ F (a x) = c + ∑ l, u l (pr x l))

/-- A genuine integral cycle in the recursive boundary, with coefficients
indexed by a finite list of arguments. Entries may repeat. -/
def Cycle (z : X → ℤ) : Prop := (∑ x, z x • raw F v i (a x)) = 0

include ha hv in
omit [NumberField F] in
theorem cycle_value (z : X → ℤ) (hz : Cycle F v i a z) :
    δ F v i (∑ x, z x • s F v i (a x)) = 0 ∧
    π F v i (∑ x, z x • s F v i (a x)) = ∑ x, z x • periods F (i+2) (a x) := by
  constructor
  · rw [map_sum]
    simp_rw [map_zsmul,fun x => δ_symbol F v i (a x) (ha x)]
    exact hz
  · rw [map_sum]
    simp_rw [map_zsmul,fun x => π_symbol F v i (a x) (ha x),hv i le_rfl]

include ha hv hq hp in
theorem select (t : ∀ l, α l)
    (res : RestrictionRank.Restriction (SymbolRows.small α (i+2)) pr (tests F i a))
    (hr : ∀ j, j < i → RationalPeriods F v j)
    (b : Basis (Place F (i+2)) ℝ (Reg F i))
    (hb : ZagierSplit.RationalOn (δ F v i) (π F v i) b) :
    ∃ z : Place F (i+2) → X → ℤ, (∀ j, Cycle F v i a (z j)) ∧
      (matrix F (i+2) a z).det ≠ 0 ∧
      ∃ q : ℚ, q ≠ 0 ∧ (Pi.basisFun ℝ (Place F (i+2))).det (fun j => b j) =
        (q:ℝ) * (matrix F (i+2) a z).det := by
  refine ZagierBasis.select (fun x => raw F v i (a x))
    (fun x => periods F (i+2) (a x)) b ?_ ?_
  · intro z hz j
    obtain ⟨hδ,hπ⟩ := cycle_value F v i a ha hv z hz
    rw [← hπ]
    exact hb _ hδ j
  · intro L g h
    apply unique_top F i pr a res t L
    simp_rw [h]
    exact boundary_rep F v i pr a ha hv hq hp hr i le_rfl g

end ZagierIntegral
#print axioms ZagierIntegral.unique_top
#print axioms ZagierIntegral.cycle_value
#print axioms ZagierIntegral.select
