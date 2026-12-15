import ZagierConclusion
import ZagierTotallyReal

/-!
# Weight five with the regulator inputs separated

The map in weight five is required to commute with the period map on
primitive classes. Surjectivity on rational spans, including the localized
span, is a conclusion. A reference determinant proportionality is used for
the special value. Finite generation only enters the uniform index assertion.
-/
noncomputable section
open Module NumberField PeriodCriterion ZagierIntegral ZagierReference
open scoped Classical TensorProduct
namespace Zagier
set_option maxHeartbeats 7700000
set_option synthInstance.maxHeartbeats 420000
set_option synthInstance.maxSize 650
set_option maxRecDepth 5000

variable (F : Type) [Field F] [NumberField F]

/-- The same localized integral family realizes rank, generation after clearing
denominators, and the classical determinant. The two final implications isolate
the finite generation and reference determinant hypotheses. -/
theorem rational_rank_and_determinant (i : ℕ) (R : Diagram F i) {η : ℝ} (hη : 0 < η)
    (hr : ∀ j, j < i → RationalPeriods F (globalValues F) j) :
    Submodule.span ℚ (Set.range R.ψ) = ⊤ ∧
    Submodule.span ℚ ((R.ψ.comp (onCycles F (globalValues F) i)) ''
      {z : ↥(Cycles F (globalValues F) i) | ∀ a ∈ z.val.support, region F η a.val}) = ⊤ ∧
    ∃ (w : Place F (i+2) → FormalZ F)
      (h : ∀ j, sumBoundary F (globalValues F) i (w j) = 0),
      (∀ j x, x ∈ (w j).support → region F η x.val) ∧
      (∃ B : Basis (Place F (i+2)) ℚ R.K, ∀ j,
        B j = R.ψ (liftCycle F (globalValues F) i (w j) (h j))) ∧
      (∀ y : Primitives F (globalValues F) i,
        ∃ n : ℤ, 0 < n ∧ ∃! c : Place F (i+2) → ℤ, n • y =
          ∑ j, c j • liftCycle F (globalValues F) i (w j) (h j)) ∧
      (basis F i).det (fun j => classicalColumn F i (w j)) ≠ 0 ∧
      (R.ψ.range.FG →
        (ZagierBasis.combine (fun j => liftCycle F (globalValues F) i (w j) (h j))).range.FiniteIndex ∧
        ∃ n : ℤ, 0 < n ∧ ∀ y : Primitives F (globalValues F) i,
          ∃! c : Place F (i+2) → ℤ, n • y =
            ∑ j, c j • liftCycle F (globalValues F) i (w j) (h j)) ∧
      (R.borel F i →
        ∃ q : ℚ, q ≠ 0 ∧ NumberField.dedekindZeta F (↑(i+2:ℕ)) =
          (((q:ℝ) * scale F (i+2) * (basis F i).det
            (fun j => classicalColumn F i (w j)) : ℝ) : ℂ)) := by
  obtain ⟨w,h,hs,hd⟩ := integral_cycles F i hη hr
  have heq : (fun j => sumPeriods F (globalValues F) i (w j)) =
      (fun j => classicalColumn F i (w j)) :=
    funext fun j => classical_eq F _ i (global_agrees F i η) _ (hs j)
  let A := R.reference F i
  let x := fun j => liftCycle F (globalValues F) i (w j) (h j)
  obtain ⟨b,hb⟩ := basis_of_periods F (globalValues F) i A w h (by rw [heq]; exact hd)
  refine ⟨?_,?_,w,h,hs,⟨b,hb⟩,?_,hd,?_,?_⟩
  · apply top_unique
    rw [← b.span_eq]
    apply Submodule.span_mono
    rintro _ ⟨j,rfl⟩
    exact ⟨x j,(hb j).symm⟩
  · apply top_unique
    rw [← b.span_eq]
    apply Submodule.span_mono
    rintro _ ⟨j,rfl⟩
    exact ⟨⟨w j,h j⟩,hs j,(hb j).symm⟩
  · intro y
    obtain ⟨n,c,hn,hc⟩ := A.generate x b hb y
    exact ⟨n,hn,c,hc,fun _ he => A.combination_injective x b hb (he.symm.trans hc)⟩
  · intro hfg
    have hf := R.finite F i hfg
    exact ⟨A.finiteIndex x b hb hf,A.generate_uniform x b hb hf⟩
  · intro hz
    have hc : ((i+1).factorial : ℚ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos (i+1)).ne'
    have compat (j) : A.r ((1:ℝ) ⊗ₜ[ℚ] A.lift (x j)) =
        (((i+1).factorial : ℚ):ℝ) • sumPeriods F (globalValues F) i (w j) := by
      rw [Rat.cast_natCast,sumPeriods_eq]
      exact A.compatibility (x j)
    obtain ⟨_,q,hq,he⟩ := IntegralCycles.compare_borel A.k (basis F i) A.r.toLinearMap
      (fun j => A.lift (x j)) (fun j => sumPeriods F (globalValues F) i (w j))
      ((i+1).factorial : ℚ) hc compat (by rw [heq]; exact hd)
      (NumberField.dedekindZeta F (↑(i+2:ℕ))).re (scale F (i+2)) (R.covolume F i hz)
    rw [heq] at he
    exact ⟨q,hq,(ofReal_zeta F i).symm.trans (congrArg Complex.ofReal he)⟩

/-- The four diagram arguments have weights two through five, respectively.
The special-value hypothesis concerns only the reference basis in weight five. -/
theorem weight_five
    (R₂ : Diagram F 0) (R₃ : Diagram F 1) (R₄ : Diagram F 2) (R₅ : Diagram F 3)
    {η : ℝ} (hη : 0 < η)
    (hz : ∃ a : ℚ, a ≠ 0 ∧ (NumberField.dedekindZeta F 5).re =
      (a:ℝ) * scale F 5 * (basis F 3).det (fun j => R₅.reg (R₅.k j))) :
    Submodule.span ℚ (Set.range R₅.ψ) = ⊤ ∧
    finrank ℚ ↥(Submodule.span ℚ (Set.range R₅.ψ)) =
      InfinitePlace.nrRealPlaces F + InfinitePlace.nrComplexPlaces F ∧
    Submodule.span ℚ ((R₅.ψ.comp (onCycles F (globalValues F) 3)) ''
      {z : ↥(Cycles F (globalValues F) 3) | ∀ a ∈ z.val.support, region F η a.val}) = ⊤ ∧
    ∃ (w : Place F 5 → FormalZ F)
      (h : ∀ j, sumBoundary F (globalValues F) 3 (w j) = 0),
      (∀ j x, x ∈ (w j).support → region F η x.val) ∧
      (∃ B : Basis (Place F 5) ℚ R₅.K, ∀ j,
        B j = R₅.ψ (liftCycle F (globalValues F) 3 (w j) (h j))) ∧
      (∀ y : Primitives F (globalValues F) 3,
        ∃ n : ℤ, 0 < n ∧ ∃! c : Place F 5 → ℤ, n • y =
          ∑ j, c j • liftCycle F (globalValues F) 3 (w j) (h j)) ∧
      (basis F 3).det (fun j => classicalColumn F 3 (w j)) ≠ 0 ∧
      (R₅.ψ.range.FG →
        (ZagierBasis.combine (fun j => liftCycle F (globalValues F) 3 (w j) (h j))).range.FiniteIndex ∧
        ∃ n : ℤ, 0 < n ∧ ∀ y : Primitives F (globalValues F) 3,
          ∃! c : Place F 5 → ℤ, n • y =
            ∑ j, c j • liftCycle F (globalValues F) 3 (w j) (h j)) ∧
      ∃ q : ℚ, q ≠ 0 ∧ NumberField.dedekindZeta F 5 =
        (((q:ℝ) * scale F 5 * (basis F 3).det (fun j => classicalColumn F 3 (w j)) : ℝ) : ℂ) := by
  have hr (j : ℕ) (hj : j < 3) : RationalPeriods F (globalValues F) j := by
    interval_cases j
    · exact Reference.rational F _ 0 (R₂.reference F 0)
    · exact Reference.rational F _ 1 (R₃.reference F 1)
    · exact Reference.rational F _ 2 (R₄.reference F 2)
  obtain ⟨hs,hl,w,h,hn,hb,hg,hd,hf,hq⟩ := rational_rank_and_determinant F 3 R₅ hη hr
  refine ⟨hs,?_,hl,w,h,hn,hb,hg,hd,hf,?_⟩
  · rw [hs,finrank_top,finrank_eq_card_basis R₅.k,card_places]
    norm_num
  · have hborel : R₅.borel F 3 := by
      unfold Diagram.borel
      simpa only [show (↑(3+2:ℕ) : ℂ) = 5 by norm_num] using hz
    simpa only [show (↑(3+2:ℕ) : ℂ) = 5 by norm_num] using hq hborel

/-- In a totally real field the even-weight lower period spaces are zero.
The two odd-weight diagrams suffice. -/
theorem weight_five_totally_real [IsTotallyReal F]
    (R₃ : Diagram F 1) (R₅ : Diagram F 3)
    {η : ℝ} (hη : 0 < η)
    (hz : ∃ a : ℚ, a ≠ 0 ∧ (NumberField.dedekindZeta F 5).re =
      (a:ℝ) * scale F 5 * (basis F 3).det (fun j => R₅.reg (R₅.k j))) :
    Submodule.span ℚ (Set.range R₅.ψ) = ⊤ ∧
    finrank ℚ ↥(Submodule.span ℚ (Set.range R₅.ψ)) =
      InfinitePlace.nrRealPlaces F ∧
    Submodule.span ℚ ((R₅.ψ.comp (onCycles F (globalValues F) 3)) ''
      {z : ↥(Cycles F (globalValues F) 3) | ∀ a ∈ z.val.support, region F η a.val}) = ⊤ ∧
    ∃ (w : Place F 5 → FormalZ F)
      (h : ∀ j, sumBoundary F (globalValues F) 3 (w j) = 0),
      (∀ j x, x ∈ (w j).support → region F η x.val) ∧
      (∃ B : Basis (Place F 5) ℚ R₅.K, ∀ j,
        B j = R₅.ψ (liftCycle F (globalValues F) 3 (w j) (h j))) ∧
      (∀ y : Primitives F (globalValues F) 3,
        ∃ n : ℤ, 0 < n ∧ ∃! c : Place F 5 → ℤ, n • y =
          ∑ j, c j • liftCycle F (globalValues F) 3 (w j) (h j)) ∧
      (basis F 3).det (fun j => classicalColumn F 3 (w j)) ≠ 0 ∧
      (R₅.ψ.range.FG →
        (ZagierBasis.combine (fun j => liftCycle F (globalValues F) 3 (w j) (h j))).range.FiniteIndex ∧
        ∃ n : ℤ, 0 < n ∧ ∀ y : Primitives F (globalValues F) 3,
          ∃! c : Place F 5 → ℤ, n • y =
            ∑ j, c j • liftCycle F (globalValues F) 3 (w j) (h j)) ∧
      ∃ q : ℚ, q ≠ 0 ∧ NumberField.dedekindZeta F 5 =
        (((q:ℝ) * scale F 5 * (basis F 3).det (fun j => classicalColumn F 3 (w j)) : ℝ) : ℂ) := by
  have hr (j : ℕ) (hj : j < 3) : RationalPeriods F (globalValues F) j := by
    interval_cases j
    · exact ZagierComparison.totally_real_rational F _ _ (by norm_num)
    · exact Reference.rational F _ 1 (R₃.reference F 1)
    · exact ZagierComparison.totally_real_rational F _ _ (by norm_num)
  obtain ⟨hs,hl,w,h,hn,hb,hg,hd,hf,hq⟩ := rational_rank_and_determinant F 3 R₅ hη hr
  refine ⟨hs,?_,hl,w,h,hn,hb,hg,hd,hf,?_⟩
  · rw [hs,finrank_top,finrank_eq_card_basis R₅.k,card_places]
    rw [nrComplexPlaces_eq_zero_iff.mpr (inferInstance : IsTotallyReal F)]
    norm_num
  · have hborel : R₅.borel F 3 := by
      unfold Diagram.borel
      simpa only [show (↑(3+2:ℕ) : ℂ) = 5 by norm_num] using hz
    simpa only [show (↑(3+2:ℕ) : ℂ) = 5 by norm_num] using hq hborel

end Zagier
#print axioms Zagier.rational_rank_and_determinant
#print axioms Zagier.weight_five
#print axioms Zagier.weight_five_totally_real

