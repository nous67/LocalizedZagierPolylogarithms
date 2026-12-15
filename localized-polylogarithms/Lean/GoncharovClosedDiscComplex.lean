import GoncharovClosedDisc
import GoncharovClosedDiscEmbedding

/-!
# A single period test over ℂ for all number fields

The test is scalar and involves no field-dependent data. Only differences
of specializations that are sums of classical symbols in the closed unit
disc need be tested. Neither a rank condition nor a basis is used here.
-/
noncomputable section
open scoped Classical
open Goncharov GoncharovPeriod ZagierIntegral
namespace GoncharovCut.Presentation.Spec
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 420000
set_option synthInstance.maxSize 860
set_option maxRecDepth 4100

abbrev ComplexDisc := { z : ℂ // z ≠ 0 ∧ z ≠ 1 ∧ ‖z‖ ≤ 1 }

def discCombination (j : ℕ) : (ComplexDisc →₀ ℚ) →ₗ[ℚ] A ℂ :=
  Finsupp.linearCombination ℚ fun z : ComplexDisc => (affine ℂ).poly (j+2) z.val

theorem disc_weight (j : ℕ) (c : ComplexDisc →₀ ℚ) :
    discCombination j c ∈ (affine ℂ).weights (j+2) := by
  rw [discCombination,Finsupp.linearCombination_apply,Finsupp.sum]
  exact Submodule.sum_mem _ fun x _ => Submodule.smul_mem _ _
    ((affine ℂ).poly_mem_weights _ _ (by omega))

theorem disc_project (j : ℕ) (c : ComplexDisc →₀ ℚ) :
    bar ℂ (discCombination j c) =
    Finsupp.linearCombination ℚ (fun z : ComplexDisc => (formal ℂ).poly (j+2) z.val) c := by
  simp only [discCombination,Finsupp.linearCombination_apply,Finsupp.sum,map_sum,map_smul,
    bar_poly]

variable (i : ℕ)

def ComplexDiscEquations : Prop :=
  ∀ j, 4 ≤ j+2 → j ≤ i → ∀ (c : ComplexDisc →₀ ℚ) (y : A (RatFunc ℂ)),
    y ∈ (affine (RatFunc ℂ)).weights (j+2) →
    cutMod (R (j+1) (RatFunc ℂ)) y = 0 →
    atPoint (0:ℂ) y - atPoint (1:ℂ) y = discCombination j c →
    Finsupp.linearCombination ℚ (fun z : ComplexDisc => normalized (j+2) z.val) c = 0

abbrev ComplexPeriods := ℕ → Space (W ℂ) →ₗ[ℚ] ℝ

def ComplexDiscValues (P : ComplexPeriods) : Prop :=
  ∀ j, 4 ≤ j+2 → j ≤ i → ∀ z : ComplexDisc,
    P j ((formal ℂ).poly (j+2) z.val) = normalized (j+2) z.val

theorem complex_iff_values : ComplexDiscEquations i ↔
    ∃ P : ComplexPeriods, ComplexDiscValues i P := by
  constructor
  · intro h
    have he (j : ℕ) : ∃ p : Space (W ℂ) →ₗ[ℚ] ℝ, 4 ≤ j+2 → j ≤ i →
        ∀ z : ComplexDisc, p ((formal ℂ).poly (j+2) z.val) = normalized (j+2) z.val := by
      by_cases hj : 4 ≤ j+2 ∧ j ≤ i
      · have ht : LinearMap.ker (Finsupp.linearCombination ℚ fun z : ComplexDisc =>
            (formal ℂ).poly (j+2) z.val) ≤
            LinearMap.ker (Finsupp.linearCombination ℚ fun z : ComplexDisc =>
            normalized (j+2) z.val) := by
          intro c hc
          have hz := LinearMap.mem_ker.mp hc
          rw [← disc_project] at hz
          obtain ⟨y,hy,hd,hs⟩ :=
            (zero_iff_difference ℂ (j+1) _ (disc_weight j c)).mp hz
          exact LinearMap.mem_ker.mpr (h j hj.1 hj.2 c y hy hd hs)
        obtain ⟨p,hp⟩ := (relations_iff_linear _ _).mp ht
        exact ⟨p,fun _ _ => hp⟩
      exact ⟨0,fun ha hb => (hj ⟨ha,hb⟩).elim⟩
    choose P hP using he
    exact ⟨P,hP⟩
  rintro ⟨P,hP⟩ j hn hj c y hy hd hs
  have hz := (zero_iff_difference ℂ (j+1) _ (disc_weight j c)).mpr ⟨y,hy,hd,hs⟩
  rw [disc_project] at hz
  have he := congrArg (P j) hz
  simpa only [Finsupp.linearCombination_apply,Finsupp.sum,map_sum,map_smul,map_zero,
    hP j hn hj] using he

variable (F : Type) [Field F] [NumberField F] (P : ComplexPeriods)

def complexCoordinates : Periods F := fun j =>
  if 4 ≤ j+2 then
    LinearMap.pi fun σ : PeriodCriterion.Place F (j+2) =>
      (P j).comp ((embedFormal σ.val.embedding).comp ((formal F).K (j+2)).subtype)
  else GoncharovBW.pairCoordinates F j

theorem complex_global_values (hp : ComplexDiscValues i P) :
    GlobalValues F i (complexCoordinates F P) := by
  intro j hj a σ
  by_cases hn : 4 ≤ j+2
  · rw [complexCoordinates,if_pos hn]
    refine closed_extends F j σ
      ((P j).comp ((embedFormal σ.val.embedding).comp ((formal F).K (j+2)).subtype)) ?_ a
    intro x
    change P j (embedFormal σ.val.embedding ((formal F).poly (j+2) x.val.val)) = _
    rw [embedFormal_poly]
    exact hp j hn hj ⟨_,(map_ne_zero _).mpr x.val.property.1,
      fun h => x.val.property.2 (σ.val.embedding.injective (h.trans (map_one _).symm)),
      x.property⟩
  · rw [complexCoordinates,if_neg hn]
    exact GoncharovBW.pair_global_values F j (by omega) a σ

theorem complex_global (h : ComplexDiscEquations i) : GlobalTest F i := by
  obtain ⟨p,hp⟩ := (complex_iff_values i).mp h
  exact (global_iff F i).mpr ⟨_,complex_global_values i F p hp⟩

theorem complex_functional (η : ℝ) (h : ComplexDiscEquations i) : FunctionalEquation F i η :=
  global_local_test F i η (complex_global i F h)

end GoncharovCut.Presentation.Spec
open GoncharovCut.Presentation.Spec
#print axioms disc_project
#print axioms complex_iff_values
#print axioms complex_global_values
#print axioms complex_global
#print axioms complex_functional
