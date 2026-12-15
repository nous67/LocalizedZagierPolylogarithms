import FiniteANOVASolution

/-!
# Uniqueness of the equation law on the free labels

The ambient identities determine integrals against every continuous
test on the surviving box, so the solution quantifier has one witness.
-/
noncomputable section
open NumberField Finset Filter MeasureTheory WeightFive.FourierCount
open GlobalSieve MainData DirectLabels
open scoped Classical
namespace FiniteANOVA
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 210000

variable {k m r : ℕ} {F : Type} [Field F] [NumberField F]
  (P : Family (Axis F) (Fin m)) (d : Coeff F) (G : Groups (Fin m) r)
  (e : Fin k ↪ Fin m) (h : (fixedSet e).card < r)
  (u : FreeBox P e → ∀ j, ↥(P.Z j))
  (hP : ∀ j, ∀ y ∈ P.Z j, ∀ v, mixedEmbedding.normAtPlace v (TileApprox.chart F y) ≠ 0)
  (hu : ∀ z i, u z (e i) = z i)
  (hf : ∀ j ∈ fixedSet e, ∀ z y, u z j = u y j)

include hP hu hf in
theorem solution_unique :
    ∃! ν : Measure (FreeBox P e), Solution P d G e h u ν := by
  obtain ⟨x,_⟩ := (show ∀ᵐ _ ∂FreeLaw P e, True from Eventually.of_forall (fun _ => trivial)).exists
  obtain ⟨ν,hν⟩ := solution P d G e h u hP hu hf x
  refine ⟨ν,hν,?_⟩
  intro ρ hρ
  letI := hν.finite
  letI := hρ.finite
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro f
  have hg := extendFree_cont P e f.continuous
  simpa only [extendFree_fill P e u hu] using
    (hρ.evaluate _ hg x).trans (hν.evaluate _ hg x).symm

end FiniteANOVA
#print axioms FiniteANOVA.solution_unique
