import GoncharovEdgeComparisonResults
import GoncharovCircleField

/-!
# The original edges and small neighborhoods of the midpoint

We combine the edge and rank hypotheses with either a scalar functional
on the complex quotient or evaluation at the embeddings of F. Even
a different positive radius for each finite bound suffices. No radial
limits, global inversion or period data in the first two weights are
required for these depth implications.
-/
noncomputable section
open scoped Classical TensorProduct
open Module NumberField PeriodCriterion
set_option maxHeartbeats 5800000
set_option synthInstance.maxHeartbeats 470000
set_option synthInstance.maxSize 900
set_option maxRecDepth 4100

namespace GoncharovCut.Presentation.Spec
open Goncharov GoncharovPeriod GoncharovPeriod.KRS ZagierIntegral

variable (F : Type) [Field F] [NumberField F]

theorem span_enlarge (i : ℕ) {ε η : ℝ} (h : ε ≤ η)
    (hs : Submodule.span ℚ (Set.range ((formal F).symbols i (η:=ε))) = ⊤) :
    Submodule.span ℚ (Set.range ((formal F).symbols i (η:=η))) = ⊤ := by
  apply top_unique
  rw [← hs]
  apply Submodule.span_mono
  rintro _ ⟨x,rfl⟩
  have hx : region F η x.val := fun σ =>
    (x.property σ).trans_le (min_le_min h le_rfl)
  exact ⟨⟨x.val,hx⟩,rfl⟩

/-- The radii may shrink to zero as the total weight grows. -/
theorem depth_of_shrinking (η : ℝ)
    (hs : ∀ i, ∃ ε, ε ≤ η ∧ Claim F i ε) : DepthAtAllWeights F η := by
  constructor
  · intro i
    obtain ⟨_,hle,h⟩ := hs i
    exact span_enlarge F i hle h.1
  intro n hn k hk
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le' hn
  obtain ⟨_,_,h⟩ := hs m
  have test (l : ℕ) :
      (formal F).lieConclusion (degree m) (m+2) l (independent F) (anti F) (jacobi F) :=
    (((h.2 (Fin.last m)).2.2 l).2.1)
  refine ⟨(test k).1,?_⟩
  cases k with
  | zero => omega
  | succ k =>
    obtain ⟨e,he⟩ := (test k).2
    refine ⟨e,fun x t ht hm => ?_⟩
    have H := he x
    rw [Coalgebra.lieCut_evaluation] at H
    exact congrFun H ⟨t,ht,hm⟩

variable (E : ℕ → Type) [∀ n, AddCommGroup (E n)] [∀ n, Module ℚ (E n)]
    (R : EdgeRealization F E) (h : EdgeRealization.BorelRank F E)
    (a : ℕ → ℝ)

include R h in
theorem goncharov_edge_window (P : ComplexPeriods)
    (hp : ∀ i, ComplexWindowFormula i a P) (η : ℝ) (hη : 0 < η) :
    DepthAtAllWeights F η :=
  universal_depth F η hη (fun i => functional_of_window i a P F η (hp i))
    (fun i => rank_from_citations F i (EdgeRealization.comparison F E R h i))

/-- A version of the number-field statement taking the evaluation maps
in a separate Hodge target at the places. -/
theorem goncharov_edge_places
    (D : ∀ i, PlaceRealization F i (EdgeRealization.comparison F E R h i))
    (hp : ∀ i, PlaceWindowFormula F i _ (D i) a) (η : ℝ) (hη : 0 < η) :
    DepthAtAllWeights F η :=
  universal_depth F η hη (fun i => place_relations F i _ (D i) a η (hp i))
    (fun i => rank_from_citations F i (EdgeRealization.comparison F E R h i))

namespace EdgeRealization

/-- The inverse realization here is only over a number field. -/
def rawCoordinates (H : ∀ j, Place F (j+2) → R.C →ₗ[ℚ] ℝ) : Periods F := fun j =>
  LinearMap.pi fun σ => (H j σ).comp (R.ρ.symm.toLinearMap.comp
    ((LinearMap.inl ℚ (Space (W F)) (Full.G F)).comp ((formal F).K (j+2)).subtype))

variable (H : ∀ j, Place F (j+2) → R.C →ₗ[ℚ] ℝ)

theorem raw_symbol (j : ℕ) (x : Fˣ) (σ : Place F (j+2)) :
    rawCoordinates F E R H j ((formal F).letter (j+2) (by omega) x) σ =
      H j σ (R.ρ.symm ((formal F).poly (j+2) x.val,0)) := rfl

theorem raw_edge (j : ℕ) (x : E (j+2)) (σ : Place F (j+2)) :
    rawCoordinates F E R H j ((equivalence F E R j).symm x).val σ =
      H j σ (R.edge (j+2) x) := by
  change H j σ (R.ρ.symm (((equivalence F E R j).symm x).val.val,0)) = _
  rw [inverse_realizes_edge,LinearEquiv.symm_apply_apply]

/-- The identity only needs to hold for arguments in F lying in a
common archimedean window at the given finite bound. -/
def Window (i : ℕ) (ε : ℝ) : Prop :=
  ∀ j, 4 ≤ j+2 → j ≤ i → a (j+2) ≠ 0 ∧
    ∀ (x : Points F ε) (σ : Place F (j+2)),
      (H j σ (R.ρ.symm ((formal F).poly (j+2) x.val,0)) : ℂ) =
        literal (j+2) (a (j+2)) (σ.val.embedding x.val)

theorem window_values (i : ℕ) {ε η : ℝ} (he : η ≤ ε)
    (hw : Window F E R a H i ε) :
    SymbolValues F i η (fun j =>
      if 4 ≤ j+2 then rescale F a (rawCoordinates F E R H) j
      else GoncharovBW.pairCoordinates F j) := by
  intro j hj x σ
  dsimp only
  by_cases hn : 4 ≤ j+2
  · obtain ⟨ha,hp⟩ := hw j hn hj
    have hx : region F ε x.val := fun τ =>
      (x.property τ).trans_le (min_le_min he le_rfl)
    rw [if_pos hn]
    change (lead (j+2) (a (j+2))).re⁻¹ *
      H j σ (R.ρ.symm ((formal F).poly (j+2) x.val,0)) = _
    apply coordinate (by omega) ha
    rw [hp ⟨x.val,hx⟩ σ,literal_eq (by omega)]
  rw [if_neg hn]
  exact global_local F 1 η _ (GoncharovBW.pair_global_values F) j (by omega) x σ

include h in
theorem shrinking_window (hw : ∀ i, ∃ ε, 0 < ε ∧ Window F E R a H i ε)
    (η : ℝ) (hη : 0 < η) : DepthAtAllWeights F η := by
  apply depth_of_shrinking
  intro i
  obtain ⟨ε,hε,hp⟩ := hw i
  refine ⟨min η ε,min_le_left _ _,depth_from_arithmetic F i _ (lt_min hη hε) ?_
    (rank_from_citations F i (comparison F E R h i))⟩
  exact (functional_iff_relations F i _).mpr ((relationTest_iff F i _).mpr
    ⟨_,window_values F E R a H i (min_le_right η ε) hp⟩)

end EdgeRealization
end GoncharovCut.Presentation.Spec
open GoncharovCut.Presentation.Spec
#print axioms span_enlarge
#print axioms depth_of_shrinking
#print axioms goncharov_edge_window
#print axioms goncharov_edge_places
#print axioms EdgeRealization.raw_symbol
#print axioms EdgeRealization.raw_edge
#print axioms EdgeRealization.window_values
#print axioms EdgeRealization.shrinking_window
