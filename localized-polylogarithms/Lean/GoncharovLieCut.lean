import GoncharovShuffleQuotient

/-!
# An iterated cut taking values in the shuffle quotient

The entire weight space maps to Lie words on all positive truncated
weights. On depth k+1 the length-(k+1) component uses only primitive
letters. Both maps have exactly the original evaluations on every bracket.
-/
noncomputable section
open scoped Classical
open DepthLift
namespace GoncharovCut
set_option maxHeartbeats 5300000
set_option synthInstance.maxHeartbeats 440000
set_option synthInstance.maxSize 740
set_option maxRecDepth 3400

variable {V I : Type*} [AddCommGroup V] [Module ℚ V] [Fintype I] [DecidableEq I]
    (wt : I → ℕ) (n k : ℕ)
namespace Shuffle

variable (U : ℕ → Submodule ℚ V)

def dual (i : I) (a : Module.Dual ℚ V) : Module.Dual ℚ (U (wt i)) :=
  a.comp (U (wt i)).subtype

omit [Fintype I] [DecidableEq I] in
theorem dual_surj (i : I) : Function.Surjective (dual wt U i) := by
  intro a
  exact LinearMap.exists_extend a

abbrev alphabet (i : I) := ↥(Module.Basis.ofVectorSpaceIndex ℚ (U (wt i)))

/-- Words on a basis of the graded letter space, modulo all shuffles. -/
abbrev model := LieWords wt (Sigma.fst (β := alphabet wt U)) n k

def values : Submodule ℚ (Target (Module.Dual ℚ V) wt n k) :=
  wordSpace (K := fun i => ↥(U (wt i))) wt n (word wt (dual wt U) n k)

def realize (hk : 0 < k) : model wt n k U ≃ₗ[ℚ] values wt n k U :=
  wordEquiv (K := fun i => ↥(U (wt i))) wt n k (dual wt U) (fun i => Module.Basis.ofVectorSpace ℚ (U (wt i)))
    (dual_surj wt U) hk

def evaluate (hk : 0 < k) : model wt n k U →ₗ[ℚ] Target (Module.Dual ℚ V) wt n k :=
  (values wt n k U).subtype.comp (realize wt n k U hk).toLinearMap

theorem faithful (hk : 0 < k) : Function.Injective (evaluate wt n k U hk) :=
  Subtype.val_injective.comp (realize wt n k U hk).injective

end Shuffle

namespace Coalgebra
variable {F : Type*} [Field F] (B : Coalgebra F V)
    (hi : iSupIndep B.weights) (hs : B.Anti) (hj : B.Jacobi)

include hs hj in
theorem iterated_in_words (x : B.weights n) :
    B.iterated hi wt n k x ∈ Shuffle.values wt n (k+1) B.weights := by
  let f := B.tests hi wt
  let p : V → ∀ i, B.weights (wt i) := fun z i =>
    ⟨B.pi hi (wt i) z,by rw [← B.pi_range hi (wt i)]; exact ⟨z,rfl⟩⟩
  refine B.upper_of_rightNorm (K := fun i => ↥(B.weights (wt i))) wt n f (B.weights n) hs hj (Shuffle.dual wt B.weights) x k ?_
  exact rightNorm_span_of_eval B.d f k
    (fun w : Words (Module.Dual ℚ V) wt n (k+1) => w.val) (fun w => w.property.1) x.val
    (fun i a (z : ∀ i, B.weights (wt i)) => Shuffle.dual wt B.weights i a (z i)) p
    (fun _ _ _ => rfl)

/-- All homogeneous brackets of length k+1 determine a single Lie word class. -/
def lieCut : B.weights n →ₗ[ℚ] Shuffle.model wt n (k+1) B.weights :=
  (Shuffle.realize wt n (k+1) B.weights (Nat.succ_pos k)).symm.toLinearMap.comp
    ((B.iterated hi wt n k).codRestrict _ (B.iterated_in_words wt n k hi hs hj))

theorem lieCut_evaluation (x : B.weights n) :
    Shuffle.evaluate wt n (k+1) B.weights (Nat.succ_pos k) (B.lieCut wt n k hi hs hj x) =
      B.iterated hi wt n k x := by
  simp only [lieCut,Shuffle.evaluate,LinearMap.comp_apply,LinearEquiv.coe_coe,
    LinearEquiv.apply_symm_apply]
  rfl

theorem lieCut_kernel :
    LinearMap.ker (B.lieCut wt n k hi hs hj) = LinearMap.ker (B.iterated hi wt n k) := by
  ext x
  rw [LinearMap.mem_ker,LinearMap.mem_ker,← B.lieCut_evaluation wt n k hi hs hj x]
  exact ⟨fun h => by rw [h,map_zero], (injective_iff_map_eq_zero _).mp
    (Shuffle.faithful wt n (k+1) B.weights (Nat.succ_pos k)) _⟩

abbrev D (n k : ℕ) := B.depth (B.weights n) n k
abbrev gr (n k : ℕ) := B.D n (k+1) ⧸ (B.D n k).comap (B.D n (k+1)).subtype

variable (hc : B.conclusion hi wt n k)

/-- The equivalence on the graded piece really is induced by the cut. -/
def gradedLie : B.gr n k ≃ₗ[ℚ] Shuffle.model wt n (k+1) B.K :=
  (gradedEquiv (B.D n k) (B.D n (k+1)) (B.iterated hi wt n k)
    (B.words wt n (k+1)) ⟨hc.1,hc.2.1⟩).trans
      (Shuffle.realize wt n (k+1) B.K (Nat.succ_pos k)).symm

theorem gradedLie_evaluation (x : B.D n (k+1)) :
    Shuffle.evaluate wt n (k+1) B.K (Nat.succ_pos k)
      (B.gradedLie wt n k hi hc (Submodule.Quotient.mk x)) =
        B.iterated hi wt n k x.val := by
  simp only [gradedLie,Shuffle.evaluate,LinearEquiv.trans_apply,LinearMap.comp_apply,
    LinearEquiv.coe_coe]
  erw [(Shuffle.realize wt n (k+1) B.K (Nat.succ_pos k)).apply_symm_apply]
  rfl

/-- The statement includes evaluation compatibility for the induced map. -/
def lieConclusion : Prop :=
  B.D n k = LinearMap.ker (B.lieCut wt n k hi hs hj) ∧
  ∃ e : B.gr n k ≃ₗ[ℚ] Shuffle.model wt n (k+1) B.K, ∀ x : B.D n (k+1),
    Shuffle.evaluate wt n (k+1) B.K (Nat.succ_pos k) (e (Submodule.Quotient.mk x)) =
      Shuffle.evaluate wt n (k+1) B.weights (Nat.succ_pos k) (B.lieCut wt n k hi hs hj x.val)

include hc in
theorem lieConclusion_of_tests : B.lieConclusion wt n k hi hs hj := by
  refine ⟨hc.1.trans (B.lieCut_kernel wt n k hi hs hj).symm,
    B.gradedLie wt n k hi hc,fun x => ?_⟩
  rw [B.gradedLie_evaluation wt n k hi hc,B.lieCut_evaluation wt n k hi hs hj]

end Coalgebra
end GoncharovCut
#print axioms GoncharovCut.Shuffle.faithful
#print axioms GoncharovCut.Coalgebra.lieCut_kernel
#print axioms GoncharovCut.Coalgebra.gradedLie_evaluation
#print axioms GoncharovCut.Coalgebra.lieConclusion_of_tests
