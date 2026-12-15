import ZagierRank
import ZagierLocalizationOutput
import IntegralCycles

/-!
# Localized integral cycles for the classical determinant

The first theorem never refers to a K-group in the top weight.
The second uses a reference basis to compare the determinant and to
certify that the resulting integral cycles lift to a rational basis.
-/
noncomputable section
open NumberField Module PeriodCriterion
open scoped Classical TensorProduct
namespace ZagierIntegral
open ZagierComparison
set_option maxHeartbeats 7300000
set_option synthInstance.maxHeartbeats 410000
set_option maxRecDepth 4100
variable (F : Type) [Field F] [NumberField F] (v : Values F) (i : ℕ)
    {η : ℝ} (hη : 0 < η)

abbrev basis := Pi.basisFun ℝ (Place F (i+2))

theorem integral_rank (hind : Independence F i hη) (hv : Agrees F v i η)
    (hr : ∀ j, j < i → RationalPeriods F v j) :
    ∃ w : Place F (i+2) → FormalZ F, (∀ j, sumBoundary F v i (w j) = 0) ∧
      (∀ j x, x ∈ (w j).support → region F η x.val) ∧
      (basis F i).det (fun j => sumPeriods F v i (w j)) ≠ 0 := by
  obtain ⟨S,_,z,hz,hd⟩ := grid_rank F v i hη hind hv hr
  obtain ⟨w,hw,hn,he⟩ := formal_output F v i (arg F i S η)
    (fun x => ZagierSpan.excludes F x.property.2)
    (fun x => hv i le_rfl _ x.property.2)
    (η := η) (fun x => x.property.2) z hz
  refine ⟨w,hw,hn,?_⟩
  exact he.symm ▸ hd

theorem weight_two (hind : Independence F 0 hη)
    (hv : ∀ a, region F η a → v 0 a = periods F 2 a) :
    ∃ w : Place F 2 → FormalZ F, (∀ j, sumBoundary F v 0 (w j) = 0) ∧
      (∀ j x, x ∈ (w j).support → region F η x.val) ∧
      (basis F 0).det (fun j => sumPeriods F v 0 (w j)) ≠ 0 := by
  refine integral_rank F v 0 hη hind ?_ (fun j hj => False.elim (Nat.not_lt_zero _ hj))
  intro j hj
  obtain rfl := Nat.eq_zero_of_le_zero hj
  exact hv

def liftCycle (w : FormalZ F) (h : sumBoundary F v i w = 0) : (δ F v i).ker :=
  ⟨realize F v i w,(sumBoundary_eq F v i w).symm.trans h⟩

def Borel (R : Reference F v i) : Prop :=
  ∃ a : ℚ, a ≠ 0 ∧ (NumberField.dedekindZeta F (↑(i+2:ℕ))).re =
    (a:ℝ) * scale F (i+2) * (basis F i).det (fun j => R.r ((1:ℝ) ⊗ₜ[ℚ] R.k j))

theorem determinant (hind : Independence F i hη) (hv : Agrees F v i η)
    (lower : ∀ j, j < i → Nonempty (Reference F v j))
    (R : Reference F v i) (hborel : Borel F v i R) :
    ∃ (w : Place F (i+2) → FormalZ F) (h : ∀ j, sumBoundary F v i (w j) = 0),
      (∀ j x, x ∈ (w j).support → region F η x.val) ∧
      (∃ B : Basis (Place F (i+2)) ℚ R.K, ∀ j, B j = R.lift (liftCycle F v i (w j) (h j))) ∧
      (basis F i).det (fun j => sumPeriods F v i (w j)) ≠ 0 ∧
      ∃ q : ℚ, q ≠ 0 ∧ NumberField.dedekindZeta F (↑(i+2:ℕ)) =
        (((q:ℝ) * scale F (i+2) * (basis F i).det
          (fun j => sumPeriods F v i (w j)) : ℝ) : ℂ) := by
  obtain ⟨w,h,hn,hd⟩ := integral_rank F v i hη hind hv
    (fun j hj => Reference.rational F v j (lower j hj).some)
  let x := fun j => R.lift (liftCycle F v i (w j) (h j))
  have hc : ((i+1).factorial : ℚ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos (i+1)).ne'
  have compat (j) : R.r ((1:ℝ) ⊗ₜ[ℚ] x j) =
      (((i+1).factorial : ℚ):ℝ) • sumPeriods F v i (w j) := by
    rw [Rat.cast_natCast,sumPeriods_eq]
    exact R.compatibility (liftCycle F v i (w j) (h j))
  obtain ⟨hb,q,hq,he⟩ := IntegralCycles.compare_borel R.k (basis F i) R.r.toLinearMap
    x (fun j => sumPeriods F v i (w j)) ((i+1).factorial : ℚ) hc compat hd
    (NumberField.dedekindZeta F (↑(i+2:ℕ))).re (scale F (i+2)) hborel
  exact ⟨w,h,hn,hb,hd,q,hq,(ofReal_zeta F i).symm.trans (congrArg Complex.ofReal he)⟩

end ZagierIntegral
#print axioms ZagierIntegral.integral_rank
#print axioms ZagierIntegral.weight_two
#print axioms ZagierIntegral.determinant
