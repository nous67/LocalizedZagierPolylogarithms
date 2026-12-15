import SupportRow
import SlicePools

/-!
# Expressing a sum of one-label rows as a polynomial in the totals
-/
noncomputable section
open NumberField Finset Filter MeasureTheory Metric PeriodCriterion
open DirectLabels DirectBox SliceMollify FiniteANOVA
open SliceTop (Face Totals)
open SlicePeriods (labelTotals flatten)
open scoped Classical Topology ContDiff
namespace SupportRow
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 320000
set_option synthInstance.maxSize 500
set_option maxRecDepth 3900
variable {F : Type} [Field F] [NumberField F] {C : Type} [Fintype C]
  {N : ℕ} (G : Groups C (4*N+2)) (S : Finset C) (u : C → Coord F)
  {r : ℝ} (hr : 0 < r)

open MvPolynomial
abbrev Poly (F : Type) [Field F] := Totals (SlicePeriods.Axis F) ℝ

def linPoly (s : Face) (L : Coord F →L[ℝ] ℝ) : Poly F :=
  ∑ j : SlicePeriods.Axis F,
    X (j,s) * MvPolynomial.C (L ((flatten F).symm (Pi.single j 1)))

theorem linPoly_eval (s : Face) (L : Coord F →L[ℝ] ℝ)
    (v : SlicePeriods.Axis F × Face → ℝ) (x : Coord F)
    (hx : ∀ j, v (j,s) = flatten F x j) :
    eval v (linPoly s L) = L x := by
  have h : (∑ j, flatten F x j • (Pi.single j (1:ℝ) : SlicePeriods.Axis F → ℝ)) =
      flatten F x := by
    simpa only [Pi.basisFun_repr,Pi.basisFun_apply] using
      (Pi.basisFun ℝ (SlicePeriods.Axis F)).sum_repr (flatten F x)
  have he := congrArg (fun z => L ((flatten F).symm z)) h
  simp only [linPoly,map_sum,map_mul,eval_X,eval_C,hx]
  simpa only [map_sum,map_smul,smul_eq_mul,ContinuousLinearEquiv.symm_apply_apply] using he

variable (g : C → Coord F → ℝ)
  (h0 : ∀ i, g i 0 = 0)
  (hd : ∀ i, DifferentiableAt ℝ (g i) 0)

def Balanced (T : Finset C) (r : ℝ) (g : C → Coord F → ℝ) :=
  ∀ i ∈ T, ∀ l ∈ T, i ≠ l → ∀ x ∈ ball (0:Coord F) r, ∀ b ∈ ball (0:Coord F) r,
    x+b ∈ ball (0:Coord F) r → g i (x+b) = g i x + g l b

def Inside (S : Finset C) (u : C → Coord F) (r : ℝ) (x : C → Coord F) :=
  (∀ l ∈ S, x l = u l) ∧ ∀ l ∉ S, ‖x l‖ < r

include hr h0 hd in
theorem group_poly (T : Finset C) (s : Face)
    (hv : ∀ x j, labelTotals F G x (j,s) = flatten F (∑ l ∈ T, x l) j)
    (hc : S.card + 2 ≤ T.card) (hb : Balanced (T \ S) r g) :
    ∃ P : Poly F, ∀ x, Inside S u r x → eval (labelTotals F G x) P = ∑ l ∈ T, g l (x l) := by
  have hpair (i) (_ : i ∈ T \ S) : ∃ l ∈ T \ S, i ≠ l := by
    have h₁ := card_sdiff_add_card_inter T S
    have h₂ := card_le_card (show T ∩ S ⊆ S from inter_subset_right)
    by_contra h
    push Not at h
    have h₃ : (T \ S).card ≤ 1 := card_le_one.mpr fun a ha b hb =>
      (h a ha).symm.trans (h b hb)
    omega
  obtain ⟨L,hL⟩ := SupportAffine.common hr g h0 hd hpair hb
  refine ⟨linPoly s L + MvPolynomial.C
    (∑ l ∈ T ∩ S, (g l (u l) - L (u l))),fun x hx => ?_⟩
  rw [map_add,linPoly_eval s L _ _ (hv x),eval_C,map_sum]
  have he : (∑ l ∈ T ∩ S, (g l (u l) - L (u l))) =
      ∑ l ∈ T, (g l (x l) - L (x l)) := by
    refine Eq.trans ?_ (Finset.sum_subset (show T ∩ S ⊆ T from inter_subset_left) ?_)
    · exact Finset.sum_congr rfl fun l hl => by rw [hx.1 l (mem_inter.mp hl).2]
    · intro l hl hn
      have hls : l ∉ S := fun h => hn (mem_inter.mpr ⟨hl,h⟩)
      exact sub_eq_zero.mpr (hL l (mem_sdiff.mpr ⟨hl,hls⟩) _
        (mem_ball_zero_iff.mpr (hx.2 l hls)))
  rw [he,sum_sub_distrib]
  abel

include hr h0 hd in
theorem row_poly (b : ℝ) (hc : S.card + 2 ≤ 4*N+2)
    (hb : ∀ T, T = G.a ∨ T = G.b ∨ T = G.c → Balanced (T \ S) r g) :
    ∃ P : Poly F, ∀ x, Inside S u r x → eval (labelTotals F G x) P = b + ∑ l, g l (x l) := by
  obtain ⟨P,hP⟩ := group_poly G S u hr g h0 hd G.a .a (fun _ _ => rfl)
    (hc.trans_eq G.ca.symm) (hb _ (Or.inl rfl))
  obtain ⟨Q,hQ⟩ := group_poly G S u hr g h0 hd G.b .b (fun _ _ => rfl)
    (hc.trans_eq G.cb.symm) (hb _ (Or.inr (Or.inl rfl)))
  obtain ⟨R,hR⟩ := group_poly G S u hr g h0 hd G.c .c (fun _ _ => rfl)
    (hc.trans_eq G.cc.symm) (hb _ (Or.inr (Or.inr rfl)))
  refine ⟨MvPolynomial.C b + (P + Q + R),fun x hx => ?_⟩
  rw [map_add,eval_C,map_add,map_add,hP x hx,hQ x hx,hR x hx,← sum_union G.ab,
    ← sum_union (disjoint_union_left.mpr ⟨G.ac,G.bc⟩)]
  rw [G.cover]

end SupportRow
#print axioms SupportRow.linPoly_eval
#print axioms SupportRow.group_poly
#print axioms SupportRow.row_poly
