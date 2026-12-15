import GoncharovSymmetryFormal
import GoncharovBWFinal

/-!
# The rational five-term presentation and formal weight two

We retain zero and one as generators and kill them among the relations.
The five-term quotient has a canonical surjection onto the formal
weight-two primitive space. This construction does not assume that the
two presentations have the same kernel.
-/
noncomputable section
open scoped Classical
open GoncharovDilogr GoncharovCut.Presentation.Spec
namespace GoncharovBloch
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 370000
set_option synthInstance.maxSize 860
set_option maxRecDepth 3800

variable (F : Type) [Field F]

abbrev Raw := F →₀ ℚ

def gen (x : F) : Raw F := Finsupp.single x 1

def five (x y : F) : Raw F :=
  gen F x - gen F y + gen F (y/x) - gen F (y/x * ((1-x)/(1-y))) + gen F ((1-x)/(1-y))

def rel : Submodule ℚ (Raw F) :=
  Submodule.span ℚ ({gen F 0,gen F 1} ∪
    {u | ∃ x y : F, x ≠ 0 ∧ x ≠ 1 ∧ y ≠ 0 ∧ y ≠ 1 ∧ x ≠ y ∧ u = five F x y})

abbrev Pre := Raw F ⧸ rel F

def symbol (x : F) : Pre F := (rel F).mkQ (gen F x)

theorem symbol_zero : symbol F 0 = 0 := by
  rw [symbol,Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
  exact Submodule.subset_span (Or.inl (by simp))

theorem symbol_one : symbol F 1 = 0 := by
  rw [symbol,Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
  exact Submodule.subset_span (Or.inl (by simp))

theorem symbol_five : FiveRelation (symbol F) := by
  intro x y hx hx' hy hy' hxy
  have he : (rel F).mkQ (five F x y) = 0 := by
    rw [Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
    exact Submodule.subset_span (Or.inr ⟨x,y,hx,hx',hy,hy',hxy,rfl⟩)
  simpa only [five,symbol,map_add,map_sub] using he

theorem symbol_span : Submodule.span ℚ (Set.range (symbol F)) = ⊤ := by
  apply top_unique
  intro y hy
  clear hy
  obtain ⟨c,rfl⟩ := (rel F).mkQ_surjective y
  induction c using Finsupp.induction_linear with
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add x y hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | single x a =>
    rw [← Finsupp.smul_single_one,map_smul]
    exact Submodule.smul_mem _ a (Submodule.subset_span ⟨x,rfl⟩)

section Lift
variable {V : Type*} [AddCommGroup V] [Module ℚ V]
  (f : F → V) (h0 : f 0 = 0) (h1 : f 1 = 0) (hf : FiveRelation f)

include h0 h1 hf in
theorem rel_le_ker : rel F ≤ LinearMap.ker (Finsupp.linearCombination ℚ f) := by
  apply Submodule.span_le.mpr
  intro u hu
  change Finsupp.linearCombination ℚ f u = 0
  rcases hu with hu|⟨x,y,hx,hx',hy,hy',hxy,rfl⟩
  · simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hu
    rcases hu with rfl|rfl
    · rw [gen,Finsupp.linearCombination_single,one_smul,h0]
    · rw [gen,Finsupp.linearCombination_single,one_smul,h1]
  · simpa only [five,gen,map_add,map_sub,Finsupp.linearCombination_single,one_smul] using
      hf x y hx hx' hy hy' hxy

def lift : Pre F →ₗ[ℚ] V :=
  (rel F).liftQ (Finsupp.linearCombination ℚ f) (rel_le_ker F f h0 h1 hf)

theorem lift_symbol (x : F) : lift F f h0 h1 hf (symbol F x) = f x := by
  rw [lift,symbol,Submodule.mkQ_apply,Submodule.liftQ_apply,gen,
    Finsupp.linearCombination_single,one_smul]

end Lift

variable [NumberField F]

private def letter (x : F) : ↥((formal F).K 2) :=
  ⟨(formal F).poly 2 x,by
    rw [weight_two_K]
    exact (formal F).poly_mem_weights 2 x (by decide)⟩

def proj : Pre F →ₗ[ℚ] ↥((formal F).K 2) :=
  lift F (letter F) (Subtype.ext (formal_poly_zero F)) (Subtype.ext (formal_poly_one F))
    (fun x y hx hx' hy hy' hxy => Subtype.ext (formal_five F x y hx hx' hy hy' hxy))

theorem proj_symbol (x : F) : (proj F (symbol F x)).val = (formal F).poly 2 x := by
  rw [proj,lift_symbol]
  rfl

theorem proj_onto : Function.Surjective (proj F) := by
  let P := ((formal F).K 2).subtype.comp (proj F)
  have h : (formal F).K 2 =
      Submodule.span ℚ (Set.range fun x : Fˣ => (formal F).poly 2 x) :=
    (formal F).primitive_span 0 id (weight_two_diagonal F) 0
  have hs : (formal F).K 2 ≤ LinearMap.range P := by
    rw [h]
    apply Submodule.span_le.mpr
    rintro _ ⟨x,rfl⟩
    exact ⟨symbol F x,proj_symbol F x⟩
  intro y
  obtain ⟨x,hx⟩ := hs y.property
  exact ⟨x,Subtype.ext hx⟩

end GoncharovBloch
open GoncharovBloch
#print axioms symbol_zero
#print axioms symbol_one
#print axioms symbol_five
#print axioms symbol_span
#print axioms rel_le_ker
#print axioms lift_symbol
#print axioms proj_symbol
#print axioms proj_onto
