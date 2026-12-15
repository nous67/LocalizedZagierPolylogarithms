import ZagierLocalizationSymbols

/-!
# Support of integral combinations of classical symbols

The rationality condition is required only on the cycles supported
in the chosen archimedean region. Boundaries take values in the
original integral groups over all arguments throughout.
-/
noncomputable section
open NumberField Module PeriodCriterion
open scoped Classical
namespace ZagierIntegral
variable (F : Type) [Field F] (η : ℝ)

def Supported (z : FormalZ F) : Prop :=
  ∀ a ∈ z.support, region F η a.val

def supportGroup : AddSubgroup (FormalZ F) where
  carrier := {z | Supported F η z}
  zero_mem' := by simp [Supported]
  add_mem' := by
    intro x y hx hy a ha
    rcases Finset.mem_union.mp (Finsupp.support_add ha) with h | h
    · exact hx a h
    · exact hy a h
  neg_mem' := by
    intro x hx a ha
    exact hx a (by simpa using ha)

theorem supported_single (a : Args F) (ha : region F η a.val) :
    Supported F η (Finsupp.single a 1) := by
  intro b hb
  have h : b = a := by
    by_contra hn
    exact (Finsupp.mem_support_iff.mp hb) (Finsupp.single_eq_of_ne hn)
  exact h.symm ▸ ha

variable [NumberField F]

def LocalRational (v : Values F) (ε : ℝ) (j : ℕ) : Prop :=
  ∃ b : Basis (Place F (j+2)) ℝ (Reg F j), ∀ z : FormalZ F,
    Supported F ε z → sumBoundary F v j z = 0 → ∀ l,
      ∃ r : ℚ, b.coord l (sumPeriods F v j z) = (r:ℝ)

end ZagierIntegral
#print axioms ZagierIntegral.supported_single
