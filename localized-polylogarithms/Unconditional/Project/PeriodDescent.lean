import UpperRank
import BaseChange
import ScalarDescent

/-!
# Descending rational period coordinates

A number field F embeds in a totally imaginary field L. In each weight the
lower weights over F supply a basis of period columns. Its extension to L is
independent over the reals. Rationality in L then descends to this basis
even when F has mixed signature. No descent of K-theory or regulator lattices
is assumed.
-/

noncomputable section
open Module NumberField PeriodCriterion ZagierIntegral ZagierReference
open scoped Classical
namespace BBDR.PeriodDescent
set_option maxHeartbeats 4400000
set_option synthInstance.maxHeartbeats 340000
set_option synthInstance.maxSize 950
set_option maxRecDepth 4400

variable (F : Type) [Field F] [NumberField F] (i : ℕ)

abbrev RationalAt := RationalPeriods F (globalValues F) i

omit [NumberField F] in
theorem on_cycles (a : Basis (Place F (i+2)) ℝ (Reg F i))
    (ha : ZagierSplit.RationalOn (δ F (globalValues F) i) (π F (globalValues F) i) a)
    (z : Cycle F i) (j : Place F (i+2)) :
    ∃ q : ℚ, a.coord j (cyclePeriod F i z) = (q : ℝ) := by
  change ∃ q : ℚ, a.coord j (sumPeriods F (globalValues F) i z.val) = (q : ℝ)
  rw [← onCycles_period]
  exact ha _ (onCycles F (globalValues F) i z).property j

omit [NumberField F] in
theorem lift_rational (L : Type) [Field L] [NumberField L] [Algebra F L]
    (a : Basis (Place L (i+2)) ℝ (Reg L i))
    (ha : ZagierSplit.RationalOn (δ L (globalValues L) i) (π L (globalValues L) i) a)
    (z : Cycle F i) (j : Place L (i+2)) :
    ∃ q : ℚ, a.coord j (BaseChange.reg F L i (cyclePeriod F i z)) = (q : ℝ) := by
  have h := on_cycles L i a ha (BaseChange.cycle F L i z) j
  change ∃ q : ℚ, a.coord j
    (sumPeriods L (globalValues L) i (BaseChange.push F L z.val)) = (q : ℝ) at h
  rw [BaseChange.periods] at h
  exact h

theorem descend_one (L : Type) [Field L] [NumberField L] [Algebra F L]
    (hl : RationalAt L i) (lower : ∀ j, j < i → RationalAt F j) :
    RationalAt F i := by
  obtain ⟨b,hb⟩ := hl
  obtain ⟨w,hw,hs,hd⟩ := Zagier.integral_cycles F i one_pos lower
  let z : Place F (i+2) → Cycle F i := fun j => ⟨w j,hw j⟩
  have hcol : (fun j => cyclePeriod F i (z j)) =
      fun j => classicalColumn F i (w j) :=
    funext fun j => classical_eq F _ i (global_agrees F i 1) _ (hs j)
  rw [← hcol] at hd
  obtain ⟨hi,ht⟩ := (basis F i).is_basis_iff_det.mpr (isUnit_iff_ne_zero.mpr hd)
  let a := Basis.mk hi ht.ge
  have ha : ∀ j k, ∃ q : ℚ,
      b.coord k (BaseChange.reg F L i (a j)) = (q : ℝ) := by
    intro j
    simp only [a,Basis.coe_mk]
    exact lift_rational F i L b hb (z j)
  refine ⟨a,fun x hx => ?_⟩
  let u : Primitives F (globalValues F) i := ⟨x,hx⟩
  obtain ⟨y,hy⟩ := onCycles_surjective F (globalValues F) i u
  have he : cyclePeriod F i y = π F (globalValues F) i x := by
    change sumPeriods F (globalValues F) i y.val = _
    rw [← onCycles_period,hy]
  rw [← he]
  exact ScalarDescent.coordinates a b _ (BaseChange.reg_injective F L i) ha _
    (lift_rational F i L b hb y)

theorem descend (L : Type) [Field L] [NumberField L] [Algebra F L]
    (hl : ∀ j ≤ i, RationalAt L j) : RationalAt F i := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    exact descend_one F i L (hl i le_rfl) fun j hj =>
      ih j hj (fun k hk => hl k (hk.trans hj.le))

/-- A square root of -1 rules out every real embedding. -/
theorem no_real {L : Type} [Field L] [NumberField L] (x : L) (hx : x^2 = -1) : IsTotallyComplex L where
  isComplex v := InfinitePlace.not_isReal_iff_isComplex.mp fun h => by
    have he := congrArg (v.embedding_of_isReal h) hx
    rw [map_pow,map_neg,map_one] at he
    exact (not_le.mpr (neg_one_lt_zero : (-1 : ℝ) < 0)) (he ▸ sq_nonneg _)

theorem of_imaginary (h : ∀ (L : Type) [Field L] [NumberField L] [IsTotallyComplex L],
    ∀ j ≤ i, RationalAt L j) : RationalAt F i := by
  obtain ⟨x,hx⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : AlgebraicClosure F) zero_lt_two
  let L := IntermediateField.adjoin F ({x} : Set (AlgebraicClosure F))
  letI : FiniteDimensional F L := IntermediateField.adjoin.finiteDimensional
    (Algebra.IsIntegral.isIntegral (R := F) x)
  letI : NumberField L := NumberField.of_module_finite F L
  let u : L := ⟨x,IntermediateField.mem_adjoin_simple_self F x⟩
  letI : IsTotallyComplex L := no_real u (by
    apply Subtype.ext
    change x^2 = (-1 : AlgebraicClosure F)
    exact hx)
  exact descend F i L (h L)

end BBDR.PeriodDescent
#print axioms BBDR.PeriodDescent.descend
#print axioms BBDR.PeriodDescent.of_imaginary
