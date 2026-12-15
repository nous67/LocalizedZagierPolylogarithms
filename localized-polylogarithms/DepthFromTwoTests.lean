import SourceFullResults
import GoncharovTriPeriod
import GoncharovUniversalDepth

/-!
# Two tests sufficient for the number-field depth conclusions

Check this file in the project directory with
    lake env lean -s65536 ../DepthFromTwoTests.lean
if the file is kept beside the Lean directory.

The first input bounds the FULL kernel, including cuts involving logarithms.
The second only tests relations between classical symbols in one fixed
neighborhood, starting at weight four. No assumption uses a depth filtration,
a shuffle quotient, the zeta determinant, or a regulator lattice.

The last theorem, depth_from_lower_data, replaces the formal kernel bound
and relation test by hypotheses on a comparison in each degree. It proves
injectivity of the restricted comparisons by induction. The mathematical
interpretation of its four premises is in the accompanying manuscript.
-/
noncomputable section
open scoped Classical TensorProduct
open Goncharov GoncharovPeriod GoncharovCut GoncharovCut.Presentation
open GoncharovCut.Presentation.Spec

namespace NumberFieldAudit
set_option maxHeartbeats 5800000
set_option synthInstance.maxHeartbeats 470000
set_option synthInstance.maxSize 900
set_option maxRecDepth 4200

variable (F : Type) [Field F] [NumberField F]

/-- In weight j+2 the kernel of the full cut has dimension at most
the number of places of the specified parity. -/
def FullBound : Prop :=
  ∀ j : ℕ, Module.Finite ℚ (LinearMap.ker (primitiveCut F j)) ∧
    Module.finrank ℚ (LinearMap.ker (primitiveCut F j)) ≤
      Fintype.card (PeriodCriterion.Place F (j+2))

/-- Points F 1 uses the built-in cap 1/4. Every rational relation between
the classical symbols in that window must also hold among the corrected
real period vectors in that same weight. -/
def HighRelations : Prop :=
  ∀ j : ℕ, 2 ≤ j →
    LinearMap.ker (Finsupp.linearCombination ℚ fun x : Points F 1 =>
      (formal F).letter (j+2) (by omega) (asUnit x)) ≤
    LinearMap.ker (Finsupp.linearCombination ℚ fun (x : Points F 1)
      (σ : PeriodCriterion.Place F (j+2)) => normalized (j+2) (σ.val.embedding x.val))

theorem all_relations (h : HighRelations F) (i : ℕ) (η : ℝ) :
    RelationTest F i η := by
  intro j _
  by_cases hj : 2 ≤ j
  · obtain ⟨p,hp⟩ := (relations_iff_linear _ _).mp (h j hj)
    apply (relations_iff_linear _ _).mpr
    refine ⟨p,fun x => ?_⟩
    have hx : PeriodCriterion.region F 1 x.val := by
      intro σ
      exact (x.property σ).trans_le
        (le_min ((min_le_right _ _).trans (by norm_num)) (min_le_right _ _))
    exact hp ⟨x.val,hx⟩
  · exact ((functional_iff_relations F 1 η).mp (GoncharovBW.pair_functional F η)) j
      (by omega)

theorem depth_from_two_tests (b : FullBound F) (h : HighRelations F) :
    Generation F ∧ FullClassicalSpan F ∧ DepthCriterion F ∧ Graded F ∧ AssembledGraded F := by
  have d (η : ℝ) (hη : 0 < η) : DepthAtAllWeights F η :=
    universal_depth F η hη
      (fun i => (functional_iff_relations F i η).mpr (all_relations F h i η))
      (fun _ j _ => b j)
  obtain ⟨c,dk,g⟩ := cmrr F (d 1 one_pos)
  exact ⟨fun η hη => (d η hη).1,full_classical F c,dk,g,assemble_graded F g⟩

end NumberFieldAudit
#print axioms NumberFieldAudit.all_relations
#print axioms NumberFieldAudit.depth_from_two_tests

/-!
## From the Hodge word formula to the second test

Here X j may be the inverse image of the truncated kernel in arithmetic
weight j+2. Only descent of the period through r is used. The comparison
map may have a kernel, and no choice of a linear section is needed.
-/
namespace NumberFieldAudit
open GoncharovPeriod.KRS
set_option maxHeartbeats 5800000
set_option synthInstance.maxHeartbeats 470000
set_option synthInstance.maxSize 900
set_option maxRecDepth 4200

variable (F : Type) [Field F] [NumberField F]
    (X : ℕ → Type) [∀ j, AddCommGroup (X j)] [∀ j, Module ℚ (X j)]
    (r : ∀ j, X j →ₗ[ℚ] ↥((formal F).K (j+2)))

/-- Weightwise raw periods descend along the word map and agree on
arithmetic lifts with the unscaled expression of KRS II, Lemma 7.4. -/
def PeriodDescent : Prop :=
  ∀ j : ℕ, 2 ≤ j →
    ∃ (a : ℝ) (p : X j →ₗ[ℚ] (PeriodCriterion.Place F (j+2) → ℝ)),
      a ≠ 0 ∧ LinearMap.ker (r j) ≤ LinearMap.ker p ∧
      ∀ x : Points F 1, ∃ u : X j,
        r j u = (formal F).letter (j+2) (by omega) (asUnit x) ∧
        ∀ σ : PeriodCriterion.Place F (j+2),
          (p u σ : ℂ) = literal (j+2) a (σ.val.embedding x.val)

theorem highRelations_of_period_descent (hd : PeriodDescent F X r) :
    HighRelations F := by
  intro j hj
  obtain ⟨a,p,ha,hk,hl⟩ := hd j hj
  let T := ((LinearMap.ker (r j)).liftQ p hk).comp (r j).quotKerEquivRange.symm.toLinearMap
  obtain ⟨f,hf⟩ := LinearMap.exists_extend T
  have hfp (u : X j) : f (r j u) = p u := by
    have h := LinearMap.congr_fun hf ((r j).quotKerEquivRange ((LinearMap.ker (r j)).mkQ u))
    change f (r j u) = (LinearMap.ker (r j)).liftQ p hk
      ((r j).quotKerEquivRange.symm ((r j).quotKerEquivRange ((LinearMap.ker (r j)).mkQ u))) at h
    rw [LinearEquiv.symm_apply_apply,Submodule.mkQ_apply,Submodule.liftQ_apply] at h
    exact h
  apply (relations_iff_linear _ _).mpr
  refine ⟨(lead (j+2) a).re⁻¹ • f,fun x => ?_⟩
  obtain ⟨u,hu,hval⟩ := hl x
  rw [← hu,LinearMap.smul_apply,hfp]
  funext σ
  have he := hval σ
  rw [literal_eq (by omega)] at he
  exact coordinate (by omega) ha he

end NumberFieldAudit
#print axioms NumberFieldAudit.highRelations_of_period_descent

namespace NumberFieldAudit
set_option maxHeartbeats 5800000
set_option synthInstance.maxHeartbeats 470000
set_option synthInstance.maxSize 900
set_option maxRecDepth 4200

/-- It suffices to lift the target primitives. Comparing the vanishing of the
two cuts carries the rank bound across. If the target attains that bound,
the resulting bijection on primitives detects the entire kernel of r. -/
private theorem primitive_lift
    {X Y W Z : Type*} [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
    [AddCommGroup W] [Module ℚ W] [AddCommGroup Z] [Module ℚ Z]
    (r : X →ₗ[ℚ] Y) (b : X →ₗ[ℚ] W) (d : Y →ₗ[ℚ] Z)
    (hlift : ∀ y : LinearMap.ker d, ∃ x, r x = y.val)
    (hk : ∀ x, b x = 0 ↔ d (r x) = 0)
    (m : ℕ) (hb : Module.Finite ℚ (LinearMap.ker b) ∧
      Module.finrank ℚ (LinearMap.ker b) ≤ m) :
    (Module.Finite ℚ (LinearMap.ker d) ∧ Module.finrank ℚ (LinearMap.ker d) ≤ m) ∧
    (Module.finrank ℚ (LinearMap.ker d) = m → Function.Injective r) := by
  let f : ↥(LinearMap.ker b) →ₗ[ℚ] ↥(LinearMap.ker d) :=
    (r.comp (LinearMap.ker b).subtype).codRestrict _ (fun x =>
      LinearMap.mem_ker.mpr ((hk x.val).mp (LinearMap.mem_ker.mp x.property)))
  have hf : Function.Surjective f := by
    intro y
    obtain ⟨x,hx⟩ := hlift y
    have hdx : d (r x) = 0 := by
      rw [hx]
      exact LinearMap.mem_ker.mp y.property
    exact ⟨⟨x, LinearMap.mem_ker.mpr ((hk x).mpr hdx)⟩, Subtype.ext hx⟩
  letI := hb.1
  letI : Module.Finite ℚ (LinearMap.ker d) := Module.Finite.of_surjective f hf
  have le : Module.finrank ℚ (LinearMap.ker d) ≤ Module.finrank ℚ (LinearMap.ker b) := by
    have hr := LinearMap.finrank_range_add_finrank_ker f
    rw [LinearMap.range_eq_top.mpr hf,finrank_top] at hr
    exact hr ▸ Nat.le_add_right _ _
  refine ⟨⟨inferInstance, le.trans hb.2⟩, fun hdim => ?_⟩
  have he := le_antisymm (hb.2.trans_eq hdim.symm) le
  have hi : Function.Injective f :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank he).mpr hf
  apply (injective_iff_map_eq_zero r).mpr
  intro x hx
  have bx := (hk x).mpr (by rw [hx, map_zero])
  let z : LinearMap.ker b := ⟨x,LinearMap.mem_ker.mpr bx⟩
  have hz : f z = 0 := Subtype.ext hx
  exact congrArg Subtype.val (hi (hz.trans (map_zero f).symm))

/-- In weight j+2 one may take X j to be the inverse image of the formal
truncated kernel under a comparison map and b j to be the full source cut
restricted to that inverse image. Surjectivity of r j implies hlift j.
In hk only lower comparisons are known to be injective. At j = 0 this
requires the weight-two cut comparison, including its weight-one factors. -/
theorem lower_comparison (F : Type) [Field F] [NumberField F] (h : HighRelations F)
    {X W : ℕ → Type} [∀ j, AddCommGroup (X j)] [∀ j, Module ℚ (X j)]
    [∀ j, AddCommGroup (W j)] [∀ j, Module ℚ (W j)]
    (r : ∀ j, X j →ₗ[ℚ] ↥((formal F).K (j+2)))
    (b : ∀ j, X j →ₗ[ℚ] W j)
    (hlift : ∀ j, ∀ y : LinearMap.ker (primitiveCut F j), ∃ x, r j x = y.val)
    (hk : ∀ j, (∀ k, k < j → Function.Injective (r k)) →
      ∀ x, b j x = 0 ↔ primitiveCut F j (r j x) = 0)
    (hb : ∀ j, Module.Finite ℚ (LinearMap.ker (b j)) ∧
      Module.finrank ℚ (LinearMap.ker (b j)) ≤ Fintype.card (PeriodCriterion.Place F (j+2))) :
    FullBound F ∧ ∀ j, Function.Injective (r j) := by
  have ind : ∀ j, (Module.Finite ℚ (LinearMap.ker (primitiveCut F j)) ∧
      Module.finrank ℚ (LinearMap.ker (primitiveCut F j)) ≤
      Fintype.card (PeriodCriterion.Place F (j+2))) ∧ Function.Injective (r j) := by
    intro j
    induction j using Nat.strong_induction_on with
    | h j ih =>
      obtain ⟨bound, close⟩ := primitive_lift (r j) (b j) (primitiveCut F j) (hlift j)
        (hk j (fun k hkj => (ih k hkj).2)) _ (hb j)
      have bp : PrimitiveBound F j := by
        intro k hkj
        rcases hkj.eq_or_lt with e | lt
        · subst k
          exact bound
        · exact (ih k lt).1
      have eq := exact_dimension F j 1 one_pos
        ((functional_iff_relations F j 1).mpr (all_relations F h j 1)) bp j le_rfl
      exact ⟨bound, close eq.2⟩
  exact ⟨fun j => (ind j).1, fun j => (ind j).2⟩

end NumberFieldAudit
#print axioms NumberFieldAudit.lower_comparison

namespace NumberFieldAudit
set_option maxHeartbeats 5800000
set_option synthInstance.maxHeartbeats 470000
set_option synthInstance.maxSize 900
set_option maxRecDepth 4200

/-- An alternative comparison argument. Only a lower-weight test of
cut compatibility is needed. No injectivity of r is a premise. -/
theorem depth_from_lower_data (F : Type) [Field F] [NumberField F]
    {X W : ℕ → Type} [∀ j, AddCommGroup (X j)] [∀ j, Module ℚ (X j)]
    [∀ j, AddCommGroup (W j)] [∀ j, Module ℚ (W j)]
    (r : ∀ j, X j →ₗ[ℚ] ↥((formal F).K (j+2)))
    (b : ∀ j, X j →ₗ[ℚ] W j)
    (hd : PeriodDescent F X r)
    (hlift : ∀ j, ∀ y : LinearMap.ker (primitiveCut F j), ∃ x, r j x = y.val)
    (hk : ∀ j, (∀ k, k < j → Function.Injective (r k)) →
      ∀ x, b j x = 0 ↔ primitiveCut F j (r j x) = 0)
    (hb : ∀ j, Module.Finite ℚ (LinearMap.ker (b j)) ∧
      Module.finrank ℚ (LinearMap.ker (b j)) ≤
        Fintype.card (PeriodCriterion.Place F (j+2))) :
    (∀ j, Function.Injective (r j)) ∧ Generation F ∧ FullClassicalSpan F ∧
      DepthCriterion F ∧ Graded F ∧ AssembledGraded F := by
  have h := highRelations_of_period_descent F X r hd
  obtain ⟨bound,inj⟩ := lower_comparison F h r b hlift hk hb
  exact ⟨inj,depth_from_two_tests F bound h⟩

end NumberFieldAudit
#print axioms NumberFieldAudit.depth_from_lower_data
