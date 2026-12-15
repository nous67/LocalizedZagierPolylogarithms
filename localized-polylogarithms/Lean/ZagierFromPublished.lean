import ZagierCited
import GoncharovInducedInput

/-!
# The deduction of the localized Zagier formula from two inputs

The proof works with a fixed rational target and map. There is also
a version without a supplied map in which it is constructed uniquely.
The two input statements involve no formal correlators, homology
generators, higher period equations or primitive dimensions.
-/
noncomputable section
open scoped Classical TensorProduct
open Module NumberField PeriodCriterion ZagierIntegral ZagierReference
namespace BBDR
set_option maxHeartbeats 6400000
set_option synthInstance.maxHeartbeats 490000
set_option synthInstance.maxSize 950
set_option maxRecDepth 4400

variable (F : Type) [Field F] [NumberField F] (i : ℕ)
    {E : Type} [AddCommGroup E] [Module ℚ E]
    (r : E →ₗ[ℚ] Reg F i)
    (hr : BorelLaw F i r) (g : Quot F i →+ E) (hg : RegulatorFormula F i r g)

def citedInput : Input F i where
  K := E
  k := hr.choose
  regulator := ((extendPlaces F i).restrictScalars ℚ).comp r
  parity x := extend_parity F i (r x)
  lattice := ((borel_nondegenerate F i r hr).2).map' (extendPlaces F i)
    (LinearMap.ker_eq_bot.mpr (extend_injective F i))
  poly := canonical i
  ψ := g
  formula z := by
    rw [evaluate_eq]
    change extendPlaces F i (r (g (mk F i z))) = _
    rw [hg,map_smul,extend_periods]

theorem citedInput_volume : (citedInput F i r hr g hg).volume F i := by
  refine ⟨_,(borel_nondegenerate F i r hr).1,?_⟩
  simp only [citedInput,LinearMap.comp_apply,LinearMap.restrictScalars_apply,project_extend]
  exact hr.choose_spec.choose_spec

/-- The target and the map are parameters. No bundled diagram occurs
in the conclusion. The witnesses are the same in all clauses. -/
def LocalizedRank (ψ : Quot F i →+ E) (η : ℝ) : Prop :=
  finrank ℚ (ℚ ⊗[ℤ] ↥ψ.range) = Fintype.card (Place F (i+2)) ∧
  ∃ w : Place F (i+2) → Cycle F i,
    (∀ j x, x ∈ (w j).val.support → region F η x.val) ∧
    (∃ b : Basis (Place F (i+2)) ℚ E, ∀ j, b j = ψ (mk F i (w j))) ∧
    (basis F i).det (fun j => classicalColumn F i (w j).val) ≠ 0 ∧
    ∃ q : ℚ, q ≠ 0 ∧ dedekindZeta F (↑(i+2:ℕ)) =
      (((q:ℝ) * scale F (i+2) * (basis F i).det
        (fun j => classicalColumn F i (w j).val) : ℝ) : ℂ)

def CitedAt : Prop :=
  ∃ (K : Type) (_ : AddCommGroup K) (_ : Module ℚ K) (ρ : K →ₗ[ℚ] Reg F i),
    BorelLaw F i ρ ∧ ContainsPeriods F i ρ

theorem input_of_cited (h : CitedAt F i) : Nonempty (Input F i) := by
  obtain ⟨K,u,v,ρ,hρ,hc⟩ := h
  letI := u
  letI := v
  exact ⟨citedInput F i ρ hρ _ (regulatorLift_formula F i ρ hρ hc)⟩

variable (lower : ∀ j, j < i → CitedAt F j)
include lower

include hr hg in
theorem zagier_from_citations {η : ℝ} (hη : 0 < η) :
    LocalizedRank F i g η :=
  manuscript F i (citedInput F i r hr g hg) η hη
    (fun j hj => input_of_cited F j (lower j hj)) (citedInput_volume F i r hr g hg)

include hr in
theorem zagier_from_containment (hc : ContainsPeriods F i r) :
    ∃! ψ : Quot F i →+ E, RegulatorFormula F i r ψ ∧
      ∀ η : ℝ, 0 < η → LocalizedRank F i ψ η := by
  have h := regulatorLift_formula F i r hr hc
  exact ⟨regulatorLift F i r hr hc, ⟨h,fun _ hη =>
    zagier_from_citations F i r hr _ h lower hη⟩,fun _ hu =>
      regulatorLift_unique F i r hr hc _ hu.1⟩

end BBDR
#print axioms BBDR.citedInput_volume
#print axioms BBDR.input_of_cited
#print axioms BBDR.zagier_from_citations
#print axioms BBDR.zagier_from_containment
