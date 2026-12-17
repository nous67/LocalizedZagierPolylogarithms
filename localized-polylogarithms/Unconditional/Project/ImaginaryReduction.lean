import PeriodDescent

/-!
# Localization from a comparison over totally imaginary number fields

For the nonvanishing assertion at weight n only lower weights over totally
imaginary fields are needed. For the special value at weight n add that weight
to the comparison and supply a single global determinant over the original
field. This last arithmetic input is deliberately visible in the statement.
-/
noncomputable section
open Module NumberField PeriodCriterion ZagierIntegral ZagierReference
open scoped Classical
namespace BBDR.PeriodDescent
set_option maxHeartbeats 4800000
set_option synthInstance.maxHeartbeats 380000
set_option synthInstance.maxSize 950
set_option maxRecDepth 4400

variable (F : Type) [Field F] [NumberField F] (i : ℕ)

/-- A rational realization of the right size. A cycle only needs some lift. -/
structure Cover where
  E : Type
  [add : AddCommGroup E]
  [mod : Module ℚ E]
  ρ : E →ₗ[ℚ] Reg F i
  upper : UpperRank.Upper F i (E := E)
  contains : ContainsPeriods F i ρ

/-- Weights from 2 through i+1. In particular Below 0 is empty of obligations. -/
def Below (k : ℕ) : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] [IsTotallyComplex L],
    ∀ j < k, Nonempty (Cover L j)

theorem rational_of_below {k : ℕ} (h : Below k) (hi : i < k) : RationalAt F i := by
  apply of_imaginary F i
  intro L _ _ _ j hj
  induction j using Nat.strong_induction_on with
  | h j ih =>
    obtain ⟨c⟩ := h L j (lt_of_le_of_lt hj hi)
    letI := c.add
    letI := c.mod
    exact UpperRank.rational L j c.ρ c.contains
      (UpperRank.full_of_lower L j c.ρ c.upper c.contains
        fun l hl => ih l hl (hl.le.trans hj))

abbrev Tuple := Place F (i+2) → Cycle F i

def det (z : Tuple F i) : ℝ := (basis F i).det (fun j => cyclePeriod F i (z j))

theorem nonvanishing (h : Below i) {η : ℝ} (hη : 0 < η) :
    ∃ w : Tuple F i, (∀ j x, x ∈ (w j).val.support → region F η x.val) ∧
      det F i w ≠ 0 := by
  obtain ⟨w,hw,hs,hd⟩ := Zagier.integral_cycles F i hη
    (fun j hj => rational_of_below F j h hj)
  let z : Tuple F i := fun j => ⟨w j,hw j⟩
  have e : (fun j => cyclePeriod F i (z j)) =
      fun j => classicalColumn F i (w j) :=
    funext fun j => classical_eq F _ i (global_agrees F i η) _ (hs j)
  exact ⟨z,hs,by rwa [det,e]⟩

theorem ratio (hr : RationalAt F i) (v w : Tuple F i) (hv : det F i v ≠ 0)
    (hw : det F i w ≠ 0) : ∃ q : ℚ, q ≠ 0 ∧ det F i v = q * det F i w := by
  obtain ⟨a,ha⟩ := hr
  let f := (basis F i).det
  have coeff (z : Tuple F i) (hz : det F i z ≠ 0) :
      ∃ q : ℚ, q ≠ 0 ∧ det F i z = (q : ℝ) * f a := by
    let t := fun j => cyclePeriod F i (z j)
    obtain ⟨q,hq⟩ := ZagierBasis.rational_det a t (fun j => on_cycles F i a ha (z j))
    have he : det F i z = (q : ℝ) * f a := by
      rw [mul_comm,← hq]
      exact congrArg (fun g : (Reg F i) [⋀^Place F (i+2)]→ₗ[ℝ] ℝ => g t) (f.eq_smul_basis_det a)
    exact ⟨q,fun h0 => hz (by rw [he,h0,Rat.cast_zero,zero_mul]),he⟩
  obtain ⟨p,hp,ep⟩ := coeff v hv
  obtain ⟨q,hq,eq⟩ := coeff w hw
  refine ⟨p/q,div_ne_zero hp hq,?_⟩
  have hn : (q : ℝ) ≠ 0 := by exact_mod_cast hq
  rw [ep,eq,Rat.cast_div,← mul_assoc,div_mul_cancel₀ _ hn]

def GlobalValue : Prop :=
  ∃ v : Tuple F i, det F i v ≠ 0 ∧
    ∃ q : ℚ, q ≠ 0 ∧ dedekindZeta F (↑(i+2 : ℕ)) =
      (((q : ℝ) * scale F (i+2) * det F i v : ℝ) : ℂ)

/-- The conclusion uses the original recursive integral boundary and classical
Bernoulli-corrected periods on the prescribed open neighborhood. -/
def WindowValue (η : ℝ) : Prop :=
  ∃ w : Place F (i+2) → FormalZ F,
    (∀ j, sumBoundary F (globalValues F) i (w j) = 0) ∧
    (∀ j x, x ∈ (w j).support → region F η x.val) ∧
    (basis F i).det (fun j => classicalColumn F i (w j)) ≠ 0 ∧
    ∃ q : ℚ, q ≠ 0 ∧ dedekindZeta F (↑(i+2 : ℕ)) =
      (((q : ℝ) * scale F (i+2) * (basis F i).det (fun j => classicalColumn F i (w j)) : ℝ) : ℂ)

theorem localize (h : Below (i+1)) (hg : GlobalValue F i) {η : ℝ} (hη : 0 < η) :
    WindowValue F i η := by
  have low : Below i := fun L _ _ _ j hj => h L j (by omega)
  obtain ⟨w,hs,hd⟩ := nonvanishing F i low hη
  obtain ⟨v,hv,q,hq,he⟩ := hg
  obtain ⟨p,hp,ep⟩ := ratio F i (rational_of_below F i h (by omega)) v w hv hd
  have ec : det F i w = (basis F i).det (fun j => classicalColumn F i (w j).val) := by
    unfold det
    refine congrArg _ (funext fun j => ?_)
    exact classical_eq F _ i (global_agrees F i η) _ (hs j)
  refine ⟨fun j => (w j).val,fun j => (w j).property,hs,ec ▸ hd,q*p,mul_ne_zero hq hp,?_⟩
  rw [he,ep,ec,Rat.cast_mul]
  push_cast
  ring

theorem equivalence (h : Below (i+1)) {η : ℝ} (hη : 0 < η) :
    GlobalValue F i ↔ WindowValue F i η := by
  refine ⟨fun hg => localize F i h hg hη, ?_⟩
  rintro ⟨w,hw,hs,hd,hq⟩
  let v : Tuple F i := fun j => ⟨w j,hw j⟩
  have e : (fun j => cyclePeriod F i (v j)) =
      fun j => classicalColumn F i (w j) :=
    funext fun j => classical_eq F _ i (global_agrees F i η) _ (hs j)
  refine ⟨v,?_⟩
  rw [det,e]
  exact ⟨hd,hq⟩

end BBDR.PeriodDescent
#print axioms BBDR.PeriodDescent.rational_of_below
#print axioms BBDR.PeriodDescent.nonvanishing
#print axioms BBDR.PeriodDescent.ratio
#print axioms BBDR.PeriodDescent.equivalence
