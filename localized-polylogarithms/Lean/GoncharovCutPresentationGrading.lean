import GoncharovCutPresentation
import GoncharovCutGrading

/-!
# Grading and antisymmetry for quotients of cyclic words

Weight m keeps words of length m+1. The empty word vanishes in the basic
quotient. For a larger presentation, each weight projection descends as
soon as the relations are stable under taking homogeneous components.
-/
noncomputable section
open Finset
open scoped TensorProduct
namespace GoncharovCut.Presentation

variable {F : Type*}

/-- Project to the free symbols of length m+1. -/
def component (m : ℕ) : Module.End ℚ (Free F) :=
  Finsupp.linearCombination ℚ (fun L : List F => if L.length = m+1 then symbol L else 0)

@[simp] theorem component_symbol (m : ℕ) (L : List F) :
    component m (symbol L) = if L.length = m+1 then symbol L else 0 := by
  unfold component
  rw [show symbol L = Finsupp.single L 1 from rfl,Finsupp.linearCombination_single,one_smul]
  rfl

variable (W : Submodule ℚ (Free F))

def Homogeneous : Prop := ∀ m, W ≤ W.comap (component m)

/-- A convenient test for adding homogeneous generators. -/
theorem homogeneous_span (S : Set (Free F))
    (h : ∀ x ∈ S, ∀ m, component m x = x ∨ component m x = 0) :
    Homogeneous (Submodule.span ℚ S) := by
  intro m
  apply Submodule.span_le.mpr
  intro x hx
  change component m x ∈ Submodule.span ℚ S
  rcases h x hx m with he | he
  · rw [he]
    exact Submodule.subset_span hx
  · rw [he]
    exact Submodule.zero_mem _

theorem homogeneous_sup (U : Submodule ℚ (Free F))
    (hW : Homogeneous W) (hU : Homogeneous U) : Homogeneous (W ⊔ U) := by
  intro m
  refine sup_le (fun x hx => ?_) (fun x hx => ?_)
  · exact (show W ≤ W ⊔ U from le_sup_left) (show component m x ∈ W from hW m hx)
  · exact (show U ≤ W ⊔ U from le_sup_right) (show component m x ∈ U from hU m hx)

def project (hh : Homogeneous W) (m : ℕ) : Module.End ℚ (Space W) :=
  W.liftQ (W.mkQ.comp (component m)) (by
    intro x hx
    rw [LinearMap.mem_ker,LinearMap.comp_apply,Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
    exact hh m hx)

@[simp] theorem project_cor (hh : Homogeneous W) (m : ℕ) (L : List F) :
    project W hh m (cor W L) = if L.length = m+1 then cor W L else 0 := by
  rw [project,cor,Submodule.mkQ_apply,Submodule.liftQ_apply,LinearMap.comp_apply,component_symbol]
  split <;> simp [Submodule.mkQ_apply]

variable [Field F]

theorem homogeneous_basic (F : Type*) [Field F] : Homogeneous (basic F) := by
  apply homogeneous_span
  intro x hx m
  change Rel F x at hx
  cases hx with
  | cyclic L j =>
    rw [map_sub,component_symbol,component_symbol,List.length_rotate]
    split <;> simp
  | scale c L hL =>
    rw [map_sub,component_symbol,component_symbol,List.length_map]
    split <;> simp
  | sparse e L hL =>
    rw [component_symbol]
    split <;> simp

variable (hb : basic F ≤ W) (hc : Compatible W)

theorem project_eq_self (hh : Homogeneous W) (m : ℕ) {x : Space W}
    (hx : x ∈ (coalgebra W hb hc).weights m) : project W hh m x = x := by
  have h : (coalgebra W hb hc).weights m ≤
      LinearMap.ker (project W hh m - LinearMap.id) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨e,L,hL,rfl⟩
    change project W hh m (cor W (readList e L)) - cor W (readList e L) = 0
    rw [project_cor,if_pos (by simpa only [readList,List.length_map] using hL),sub_self]
  exact sub_eq_zero.mp (LinearMap.mem_ker.mp (h hx))

theorem weights_indep (hh : Homogeneous W) : iSupIndep (coalgebra W hb hc).weights := by
  intro m
  have h : (⨆ (n : ℕ) (_ : n ≠ m), (coalgebra W hb hc).weights n) ≤
      LinearMap.ker (project W hh m) := by
    refine iSup_le fun n => iSup_le fun hn => ?_
    apply Submodule.span_le.mpr
    rintro _ ⟨e,L,hL,rfl⟩
    change project W hh m (cor W (readList e L)) = 0
    rw [project_cor,if_neg (by simp only [readList,List.length_map,hL,Nat.succ.injEq]; exact hn)]
  refine Submodule.disjoint_def.mpr fun x hx hx' => ?_
  exact (project_eq_self W hb hc hh m hx).symm.trans (LinearMap.mem_ker.mp (h hx'))

theorem weights_top : (⨆ m, (coalgebra W hb hc).weights m) = ⊤ := by
  let T := ⨆ m, (coalgebra W hb hc).weights m
  have h : T.mkQ = 0 := by
    apply quotient_ext W
    intro L
    rw [Submodule.mkQ_apply,LinearMap.zero_apply,Submodule.Quotient.mk_eq_zero]
    change (coalgebra W hb hc).cor L ∈ T
    cases L with
    | nil => rw [Coalgebra.cor_nil]; exact T.zero_mem
    | cons x L =>
      exact (le_iSup (coalgebra W hb hc).weights L.length)
        ((coalgebra W hb hc).cor_mem_weights rfl)
  apply top_unique
  intro x _
  change x ∈ T
  rw [← Submodule.Quotient.mk_eq_zero]
  exact LinearMap.congr_fun h x

theorem dualBracket_antisymm (a b : Module.Dual ℚ (Space W)) :
    dualBracket (coalgebra W hb hc).d a b = -dualBracket (coalgebra W hb hc).d b a := by
  apply quotient_ext W
  intro L
  change dualBracket (descend W hc) a b (cor W L) = -dualBracket (descend W hc) b a (cor W L)
  simp only [dualBracket,LinearMap.comp_apply,descend_cor,cut,map_sum,← sum_neg_distrib]
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intro k _
  simp only [term,map_sub,TensorProduct.dualDistrib_apply]
  ring

theorem basic_weights_indep (F : Type*) [Field F] : iSupIndep (basicCoalgebra F).weights :=
  weights_indep _ le_rfl _ (homogeneous_basic F)

theorem basic_weights_top (F : Type*) [Field F] :
    (⨆ m, (basicCoalgebra F).weights m) = ⊤ :=
  weights_top _ le_rfl (basic_le_ker _ le_rfl)

theorem basic_antisymm (F : Type*) [Field F] (a b : Module.Dual ℚ (Space (basic F))) :
    dualBracket (basicCoalgebra F).d a b = -dualBracket (basicCoalgebra F).d b a :=
  dualBracket_antisymm _ le_rfl (basic_le_ker _ le_rfl) a b

end GoncharovCut.Presentation

#print axioms GoncharovCut.Presentation.homogeneous_span
#print axioms GoncharovCut.Presentation.homogeneous_sup
#print axioms GoncharovCut.Presentation.homogeneous_basic
#print axioms GoncharovCut.Presentation.project_cor
#print axioms GoncharovCut.Presentation.weights_indep
#print axioms GoncharovCut.Presentation.weights_top
#print axioms GoncharovCut.Presentation.dualBracket_antisymm
#print axioms GoncharovCut.Presentation.basic_weights_indep
#print axioms GoncharovCut.Presentation.basic_weights_top
#print axioms GoncharovCut.Presentation.basic_antisymm
