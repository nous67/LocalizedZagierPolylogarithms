import GoncharovHodgeFormula

/-!
# Hodge values on the localized classical symbols

The external inputs are descent of a scalar correlator to the formal
quotient and the identity of KRS Lemma 7.4 on the local arguments.
The classical letter is the negative of the correlator. Neither a
rank bound nor any assertion about the primitive regulator is needed.
-/
noncomputable section
open scoped Classical
open Goncharov GoncharovPeriod GoncharovPeriod.KRS
namespace GoncharovCut.Presentation.Spec
set_option maxHeartbeats 3500000
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 800
set_option maxRecDepth 3200

variable (F : Type) [Field F] [NumberField F] (i : ℕ) (η : ℝ)
    (a : ℕ → ℝ) (H : (F →+* ℂ) → List F → ℝ)

/-- The word of weight j+2 has j+1 intervening zeros. -/
def HodgeValues : Prop :=
  ∀ j, j ≤ i → a (j+2) ≠ 0 ∧ ∀ (x : Points F η) (σ : PeriodCriterion.Place F (j+2)),
    -(H σ.val.embedding (1 :: (List.replicate (j+1) 0 ++ [x.val])) : ℂ) =
      literal (j+2) (a (j+2)) (σ.val.embedding x.val)

variable (hd : ∀ σ, W F ≤ LinearMap.ker (Finsupp.linearCombination ℚ (H σ)))

def hodgeLinear (σ : F →+* ℂ) : Space (W F) →ₗ[ℚ] ℝ :=
  (W F).liftQ (Finsupp.linearCombination ℚ (H σ)) (hd σ)

omit [NumberField F] in
theorem hodge_cor (σ : F →+* ℂ) (L : List F) :
    hodgeLinear F H hd σ (cor (W F) L) = H σ L := by
  simp only [hodgeLinear,cor,symbol,Submodule.mkQ_apply,Submodule.liftQ_apply,
    Finsupp.linearCombination_single,one_smul]

def hodgePeriods : Periods F := fun j =>
  LinearMap.pi fun σ : PeriodCriterion.Place F (j+2) =>
    (hodgeLinear F H hd σ.val.embedding).comp ((formal F).K (j+2)).subtype

theorem hodge_letter (j : ℕ) (x : Points F η) (σ : PeriodCriterion.Place F (j+2)) :
    hodgePeriods F H hd j ((formal F).letter (j+2) (by omega) (asUnit x)) σ =
      -H σ.val.embedding (1 :: (List.replicate (j+1) 0 ++ [x.val])) := by
  change hodgeLinear F H hd σ.val.embedding
    (-(cor (W F) (1 :: (List.replicate (j+1) 0 ++ [x.val])))) = _
  rw [map_neg,hodge_cor]

theorem hodge_raw (hh : HodgeValues F i η a H) :
    RawValues F i η a (hodgePeriods F H hd) := by
  intro j hj
  refine ⟨(hh j hj).1,fun x σ => ?_⟩
  rw [hodge_letter,Complex.ofReal_neg,(hh j hj).2 x σ,literal_eq (by omega)]

theorem hodge_values (hh : HodgeValues F i η a H) :
    SymbolValues F i η (rescale F a (hodgePeriods F H hd)) :=
  rescale_values F i η a _ (hodge_raw F i η a H hd hh)

include hd in
theorem hodge_relation (hh : HodgeValues F i η a H) : RelationTest F i η :=
  (relationTest_iff F i η).mpr ⟨_,hodge_values F i η a H hd hh⟩

include hd in
theorem hodge_functional (hh : HodgeValues F i η a H) : FunctionalEquation F i η :=
  (functional_iff_relations F i η).mpr (hodge_relation F i η a H hd hh)


/-- Pull back one scalar correlator from the complex numbers. Only the
lengths relevant to this weight range enter the descent test. -/
def hodgePull (P : List ℂ → ℝ) (σ : F →+* ℂ) (L : List F) : ℝ :=
  if 3 ≤ L.length ∧ L.length ≤ i+3 then P (L.map σ) else 0

/-- Lemma 7.4 restricted to the punctured open disc, with no choice
of branch for classical polylogarithms outside the disc. -/
def DiscFormula (P : List ℂ → ℝ) : Prop :=
  ∀ n, 2 ≤ n → n ≤ i+2 → a n ≠ 0 ∧ ∀ z : ℂ, z ≠ 0 → ‖z‖ < 1 →
    -(P (1 :: (List.replicate (n-1) 0 ++ [z])) : ℂ) = literal n (a n) z

variable (P : List ℂ → ℝ)

theorem hodge_disc (hh : DiscFormula i a P) :
    HodgeValues F i η a (hodgePull F i P) := by
  intro j hj
  obtain ⟨ha,hp⟩ := hh (j+2) (by omega) (by omega)
  refine ⟨ha,fun x σ => ?_⟩
  have hn : σ.val.embedding x.val ≠ 0 :=
    (map_ne_zero σ.val.embedding).mpr (ZagierSpan.excludes F x.property).1
  have hu : ‖σ.val.embedding x.val‖ < 1 := by
    have hs := (abs_lt.mp (lt_of_le_of_lt
      (abs_norm_sub_norm_le (σ.val.embedding x.val) (1/2 : ℂ)) (x.property σ.val))).2
    rw [show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num] at hs
    linarith [min_le_right η (1/4)]
  have hl : 3 ≤ (1 :: (List.replicate (j+1) 0 ++ [x.val])).length ∧
      (1 :: (List.replicate (j+1) 0 ++ [x.val])).length ≤ i+3 := by
    simp only [List.length_cons,List.length_append,List.length_replicate,List.length_nil]
    omega
  rw [hodgePull,if_pos hl]
  simpa only [List.map_cons,List.map_append,List.map_replicate,List.map_nil,
    map_zero,map_one] using hp _ hn hu

variable (hP : ∀ σ, W F ≤ LinearMap.ker (Finsupp.linearCombination ℚ (hodgePull F i P σ)))

theorem hodge_disc_values (hh : DiscFormula i a P) :
    SymbolValues F i η (rescale F a (hodgePeriods F (hodgePull F i P) hP)) :=
  hodge_values F i η a _ hP (hodge_disc F i η a P hh)

include hP in
theorem hodge_disc_functional (hh : DiscFormula i a P) :
    FunctionalEquation F i η :=
  hodge_functional F i η a _ hP (hodge_disc F i η a P hh)

end GoncharovCut.Presentation.Spec
#print axioms GoncharovCut.Presentation.Spec.hodge_cor
#print axioms GoncharovCut.Presentation.Spec.hodge_letter
#print axioms GoncharovCut.Presentation.Spec.hodge_raw
#print axioms GoncharovCut.Presentation.Spec.hodge_values
#print axioms GoncharovCut.Presentation.Spec.hodge_relation
#print axioms GoncharovCut.Presentation.Spec.hodge_functional
#print axioms GoncharovCut.Presentation.Spec.hodge_disc_values
#print axioms GoncharovCut.Presentation.Spec.hodge_disc_functional
