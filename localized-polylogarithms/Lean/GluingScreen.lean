import GlobalPruning
import ScreenPrune

/-!
# A common alphabet for screening heterogeneous finite laws

Each distribution is extended by zero to the union of all supports.
Restricting a common survivor set to a single support preserves its
mass and every conditioned test, including signed and complex tests.
The identities also cover the zero-mass case using Lean's division.
-/
noncomputable section
open scoped Classical
open NumberField Finset
namespace GluingScreen

variable {F : Type} [Field F] {C : Type*} [Fintype C]
    (S : C → Finset (𝓞 F)) (w : C → 𝓞 F → ℝ)

def sites := univ.biUnion S
def extend (i : C) (x : ↥(sites S)) := if x.val ∈ S i then w i x.val else 0
def cut (S : C → Finset (𝓞 F)) (T : Finset (↥(sites S))) (i : C) :=
  (S i).filter (fun x => x ∈ T.image Subtype.val)

theorem mem (T : Finset (↥(sites S))) (i : C) (x : ↥(sites S)) :
    x.val ∈ cut S T i ↔ x ∈ T ∧ x.val ∈ S i := by
  simp only [cut, mem_filter, mem_image, Subtype.val_inj]
  simp [and_comm]

private theorem reindex {V : Type*} [AddCommMonoid V]
    (T : Finset (↥(sites S))) (i : C) (f : 𝓞 F → V) :
    ∑ x ∈ cut S T i, f x = ∑ x ∈ T, if x.val ∈ S i then f x.val else 0 := by
  have he : cut S T i =
      (T.filter (fun x => x.val ∈ S i)).image Subtype.val := by
    ext x
    simp only [cut, mem_filter, mem_image]
    constructor
    · rintro ⟨h, y, hy, rfl⟩
      exact ⟨y,⟨hy,h⟩,rfl⟩
    · rintro ⟨y,⟨hy,h⟩,rfl⟩
      exact ⟨h,y,hy,rfl⟩
  rw [he, sum_image (Subtype.val_injective.injOn), sum_filter]

theorem loss (T : Finset (↥(sites S))) (i : C) :
    ∑ x ∈ cut S T i, w i x = ∑ x ∈ T, extend S w i x :=
  reindex S T i (w i)

theorem prob (ht : ∀ i, ∑ x ∈ S i, w i x = 1) (i : C) : ∑ x, extend S w i x = 1 := by
  have hi : cut S univ i = S i := by
    apply filter_true_of_mem
    intro x hx
    exact mem_image.mpr ⟨⟨x,mem_biUnion.mpr ⟨i,mem_univ _,hx⟩⟩,mem_univ _,rfl⟩
  rw [← loss S w univ i, hi, ht]

theorem sum_eq (T : Finset (↥(sites S))) (i : C) (P : 𝓞 F → Prop) [DecidablePred P] (g : 𝓞 F → ℂ) :
    (∑ x ∈ cut S T i with P x, (GlobalPruning.condition (cut S T) w i x : ℂ) * g x) =
    ∑ x : ↥(sites S) with P x.val,
      ((WeightFive.UniformPruning.conditioned (extend S w i) T x : ℝ) : ℂ) * g x.val := by
  rw [sum_filter, sum_filter, reindex S T i]
  refine Eq.trans ?_ (sum_subset (subset_univ T) ?_)
  · refine sum_congr rfl fun x hx => ?_
    by_cases hs : x.val ∈ S i <;>
      simp [GlobalPruning.condition, WeightFive.UniformPruning.conditioned,
        extend, mem S T i x, hx, hs, loss S w T i]
  · intro x _ hx
    simp [WeightFive.UniformPruning.conditioned, hx]

end GluingScreen
#print axioms GluingScreen.mem
#print axioms GluingScreen.prob
#print axioms GluingScreen.loss
#print axioms GluingScreen.sum_eq
