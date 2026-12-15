import ZagierPublished

/-!
# The integral regulator in Theorem 2.2

Use an additive map from the integral group to the twisted complex
target. Take the covolume of its actual image after selecting one axis
per retained place. The rational regulator in the cycle diagram is
then determined by extension of scalars. Its injectivity, and equality
of the integral kernel with torsion, are consequences of the other
hypotheses.
-/
noncomputable section
open scoped Classical TensorProduct ComplexConjugate
open Module NumberField PeriodCriterion ZagierIntegral
namespace BBDR.Published
set_option maxHeartbeats 4700000
set_option synthInstance.maxHeartbeats 410000
set_option synthInstance.maxSize 950
set_option maxRecDepth 3900


variable (F : Type) [Field F] (i : ℕ)
    {A : Type} [AddCommGroup A] (r : A →+ target F i)

/-- The image in the chart given by ordinary real or imaginary parts. -/
def integralImage : Submodule ℤ (Reg F i) :=
  LinearMap.range ((coordinates F i).toAddMonoidHom.comp r).toIntLinearMap

abbrev rationalRegulator : (ℚ ⊗[ℤ] A) →ₗ[ℚ] target F i :=
  ZagierLocalization.period r

theorem maps_integral (a : A) :
    selected F i (rationalRegulator F i r) ((1:ℚ) ⊗ₜ[ℤ] a) = coordinates F i (r a) := by
  change coordinates F i (ZagierLocalization.period r _) = _
  rw [ZagierLocalization.period_one]

theorem integralImage_subset (v : integralImage F i r) :
    v.val ∈ LinearMap.range (selected F i (rationalRegulator F i r)) := by
  obtain ⟨a,ha⟩ := v.property
  exact ⟨(1:ℚ) ⊗ₜ[ℤ] a,(maps_integral F i r a).trans ha⟩

variable [NumberField F]

/-- The rank is a cardinal equality, so no separate finite-dimensionality
assumption is needed. The right side of (2.4) uses the actual image of
the integral regulator and a nonzero rational factor. -/
def IntegralBorel : Prop :=
  Module.rank ℚ (ℚ ⊗[ℤ] A) = ↑(count F i) ∧
  ∃ _ : DiscreteTopology (integralImage F i r),
    IsZLattice ℝ (integralImage F i r) ∧
    ∃ q : ℚ, q ≠ 0 ∧
      dedekindZeta F (↑(i+2:ℕ)) * (Real.sqrt |(NumberField.discr F : ℝ)| : ℂ) =
        (((q:ℝ) * Real.pi ^ ((i+2) * (finrank ℚ F - count F i)) *
          ZLattice.covolume (integralImage F i r) : ℝ) : ℂ)

theorem integral_borel (h : IntegralBorel F i r) :
    Borel F i (rationalRegulator F i r) := by
  obtain ⟨hr,hd,hL,q,_,he⟩ := h
  refine ⟨Module.finite_of_rank_eq_nat hr,finrank_eq_of_rank_eq hr,
    integralImage F i r,hd,hL,integralImage_subset F i r,q,?_⟩
  simpa only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero] using
    congrArg Complex.re he

theorem integral_kernel (h : IntegralBorel F i r) (a : A) :
    r a = 0 ↔ ∃ n : ℤ, 0 < n ∧ n • a = 0 := by
  have hi := borel_injective F i _ (borelLaw F i _ (integral_borel F i r h))
  rw [← ZagierLocalization.torsion_iff,← hi.eq_iff,maps_integral,map_zero,
    ← (coordinates F i).injective.eq_iff (a := r a),map_zero]

/-- A specific family is available without any external continuation
hypothesis. The general theorems below work for every such family. -/
def standard : Family := fun j => canonical (j+2) (by omega)

variable (P : Family) (K : ℕ → Type) [∀ n, AddCommGroup (K n)]
    (ρ : ∀ j, K (j+2) →+ target F j)

/-- Theorem 2.2 and just the commutative diagram of Theorem 4.7 imply
the localized rank and special-value conclusions. -/
theorem integral_zagier_all_weights
    (ψ : ∀ j, NativeQuot F P j →+ (ℚ ⊗[ℤ] K (j+2)))
    (hb : ∀ j, IntegralBorel F j (ρ j))
    (hg : ∀ j, Diagram F P j (rationalRegulator F j (ρ j)) (ψ j)) :
    ∀ j : ℕ, ∀ η : ℝ, 0 < η → Result F P j (ψ j) η :=
  zagier_all_weights F P (fun n => ℚ ⊗[ℤ] K n)
    (fun j => rationalRegulator F j (ρ j)) ψ (fun j => integral_borel F j _ (hb j)) hg

/-- With finite generation as in Theorem 4.7, the same inputs imply
both parts of Conjecture 4.5. -/
theorem integral_conjecture_all_weights
    (hb : ∀ j, IntegralBorel F j (ρ j))
    (hg : ∀ j, ComparisonExists F P j (rationalRegulator F j (ρ j))) :
    ∀ j, Conjecture F P j (rationalRegulator F j (ρ j)) :=
  conjecture_all_weights F P (fun n => ℚ ⊗[ℤ] K n)
    (fun j => rationalRegulator F j (ρ j)) (fun j => integral_borel F j _ (hb j)) hg

end BBDR.Published
#print axioms BBDR.Published.maps_integral
#print axioms BBDR.Published.integralImage_subset
#print axioms BBDR.Published.integral_borel
#print axioms BBDR.Published.integral_kernel
#print axioms BBDR.Published.standard
#print axioms BBDR.Published.integral_zagier_all_weights
#print axioms BBDR.Published.integral_conjecture_all_weights
