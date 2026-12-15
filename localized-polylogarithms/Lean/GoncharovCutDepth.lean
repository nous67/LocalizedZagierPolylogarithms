import GoncharovCutPrimitive
import GoncharovCutReplace
import GoncharovCutRightSpan
import GoncharovCutDynkinUpper

/-!
# Depth equals the iterated cut kernel under simultaneous generation

The single truncated cobracket, its Lie laws and the independence of
degrees suffice for the structural part. The word image is the span of
the concrete word functions on bracket trees. We do not assume an upper
word condition, iterated cut calculation, or lifts.
-/
noncomputable section
open DepthLift
namespace GoncharovCut.Coalgebra
set_option maxHeartbeats 5100000
set_option synthInstance.maxHeartbeats 330000
set_option maxRecDepth 3300

variable {F V I : Type*} [Field F] [AddCommGroup V] [Module ℚ V]
  (B : Coalgebra F V) (hi : iSupIndep B.weights) (wt : I → ℕ)
  (cover : ∀ i r, 2 ≤ r → r ≤ wt i → ∃ p, wt p = r)

def Anti : Prop := ∀ a b, dualBracket B.d a b = -dualBracket B.d b a

def Jacobi : Prop := ∀ a b c, dualBracket B.d a (dualBracket B.d b c) =
    dualBracket B.d (dualBracket B.d a b) c + dualBracket B.d b (dualBracket B.d a c)

variable (hs : B.Anti) (hj : B.Jacobi) [Fintype I] [DecidableEq I]

def words (n k : ℕ) : Submodule ℚ (Target (Module.Dual ℚ V) wt n k) :=
  wordSpace (K := fun i => ↥(B.K (wt i))) wt n (word wt (B.evaluate wt) n k)

include cover hs hj
theorem word_upper (n j : ℕ) :
    Submodule.map (B.iterated hi wt n j) (LinearMap.ker (B.iterated hi wt n (j+1))) ≤
      B.words wt n (j+1) := by
  rintro _ ⟨x,hx,rfl⟩
  let f := fun i (a : Module.Dual ℚ V) => (a.comp (B.projK (wt i))).comp (B.pi hi (wt i))
  let p : V → ∀ i, B.K (wt i) := fun z i =>
    ⟨B.projK (wt i) (B.pi hi (wt i) z),B.projK_mem _ _⟩
  have he : B.iterated hi wt n j x = B.cut wt f (B.weights n) n j x := by
    funext t
    exact B.replace_leaves hi wt (fun i => B.projK (wt i)) (fun i => B.projK_fix (wt i))
      (B.sibling hi wt cover) x hx t.val t.property.1 t.property.2
  rw [he]
  unfold words
  refine B.upper_of_rightNorm wt n f (B.weights n) hs hj (B.evaluate wt) x j ?_
  exact rightNorm_span_of_eval B.d f j
    (fun w : Words (Module.Dual ℚ V) wt n (j+1) => w.val) (fun w => w.property.1) x.val
    (fun i a (z : ∀ i, B.K (wt i)) => B.evaluate wt i a (z i)) p (fun _ _ _ => rfl)

variable (hw : ∀ i, 2 ≤ wt i) {J : Type*} (b : J → Fˣ)

def conclusion (n k : ℕ) : Prop :=
  let P := B.depth (B.weights n) n
  let δ := B.iterated hi wt n
  P k = LinearMap.ker (δ k) ∧
  Submodule.map (δ k) (P (k+1)) = B.words wt n (k+1) ∧
  Nonempty (((P (k+1)) ⧸ (P k).comap (P (k+1)).subtype) ≃ₗ[ℚ] B.words wt n (k+1))

theorem depth_from_generation
    (hgen : Submodule.span ℚ (Set.range (B.diagonal wt hw b)) = ⊤) (i : I) (k : ℕ) :
    B.conclusion hi wt (wt i) k := by
  let n := wt i
  let X := B.weights n
  let f := B.tests hi wt
  let v := B.evaluate wt
  have he := depth_eq_kernel wt n (B.diagonal wt hw b) hgen (B.depth X n)
    (B.monotone_depth X n) (B.iterated hi wt n) (B.initial_zero hi wt i)
    (fun j => word wt v n (j+1)) (B.lift X n (B.labelled_mem n) b)
    (B.upper wt f X n (B.tests_graded hi wt))
    (B.word_upper hi wt cover hs hj n)
    (B.lift_mem X n (B.labelled_mem n) b)
    (B.lift_cut wt f X n (B.labelled_mem n) v b (B.diagonal wt hw b) hw
      (B.tests_graded hi wt) (B.letter_eval hi wt hw b)) k
  exact ⟨he.1,he.2,⟨gradedEquiv _ _ _ _ he⟩⟩

end GoncharovCut.Coalgebra
#print axioms GoncharovCut.Coalgebra.word_upper
#print axioms GoncharovCut.Coalgebra.depth_from_generation
