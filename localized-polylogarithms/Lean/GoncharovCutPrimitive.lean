import GoncharovCutSibling
import GoncharovCutLift

/-!
# The actual primitive letter spaces and symbols in the truncated coalgebra
-/
noncomputable section
open Finset
namespace GoncharovCut.Coalgebra
set_option maxHeartbeats 2900000
set_option synthInstance.maxHeartbeats 230000
variable {F V I : Type*} [Field F] [AddCommGroup V] [Module ℚ V]
  (B : Coalgebra F V)

def K (n : ℕ) : Submodule ℚ V := B.weights n ⊓ LinearMap.ker B.d

theorem small_primitive (e : ℕ → Fˣ) (L : List Vertex) (h : nz L ≤ 2) :
    B.d (B.cor (readList e L)) = 0 := by
  rw [B.split]
  refine sum_eq_zero fun j _ => sum_eq_zero fun a _ => ?_
  have he := nz_total L j a
  by_cases hl : nz (left L j a) < 2
  · simp [B.sparse e _ hl]
  · have hr : nz (right L j a) < 2 := by omega
    simp [B.sparse e _ hr]

theorem poly_mem (n : ℕ) (hn : 2 ≤ n) (x : Fˣ) : B.poly n x ∈ B.K n := by
  refine ⟨B.poly_mem_weights n x (by omega),?_⟩
  apply LinearMap.mem_ker.mpr
  rw [← B.normalize (fun _ => x) 0 n hn,map_neg,B.small_primitive _ _ (by rw [nz_block]),neg_zero]

def letter (n : ℕ) (hn : 2 ≤ n) (x : Fˣ) : B.K n := ⟨B.poly n x,B.poly_mem n hn x⟩

def projK (n : ℕ) : Module.End ℚ V :=
  Submodule.IsCompl.projection (B.K n).exists_isCompl.choose_spec

theorem projK_mem (n : ℕ) (z : V) : B.projK n z ∈ B.K n := by
  have h : LinearMap.range (B.projK n) = B.K n := Submodule.IsCompl.projection_range _
  rw [← h]
  exact ⟨z,rfl⟩

theorem projK_fix (n : ℕ) (z : V) (hz : z ∈ B.weights n) (hd : B.d z = 0) :
    B.projK n z = z := Submodule.IsCompl.projection_apply_left
      (B.K n).exists_isCompl.choose_spec (⟨z,hz,hd⟩ : B.K n)

variable (hi : iSupIndep B.weights) (wt : I → ℕ) (hw : ∀ i, 2 ≤ wt i)

def evaluate (i : I) (a : Module.Dual ℚ V) : Module.Dual ℚ (B.K (wt i)) :=
  a.comp (B.K (wt i)).subtype

def diagonal {J : Type*} (b : J → Fˣ) (x : J) (i : I) : B.K (wt i) :=
  B.letter (wt i) (hw i) (b x)

theorem letter_eval {J : Type*} (b : J → Fˣ) (x : J) (i : I) (a : Module.Dual ℚ V) :
    B.tests hi wt i a (B.poly (wt i) (b x)) =
      B.evaluate wt i a (B.diagonal wt hw b x i) :=
  B.tests_apply hi wt i a (B.poly_mem (wt i) (hw i) (b x)).1

theorem labelled_mem (n : ℕ) (e : ℕ → Fˣ) (L : List Vertex) (h : L.length = n+1) :
    B.cor (readList e L) ∈ B.weights n :=
  Submodule.subset_span ⟨e,L,h,rfl⟩

def iterated (n j : ℕ) := B.cut wt (B.tests hi wt) (B.weights n) n j

theorem initial_zero (i : I) :
    LinearMap.ker (B.iterated hi wt (wt i) 0) = ⊥ := by
  apply B.initial wt _ (B.weights (wt i)) _ i rfl
  intro x h
  exact Subtype.ext (B.tests_separate hi wt i x.property h)

end GoncharovCut.Coalgebra
#print axioms GoncharovCut.Coalgebra.small_primitive
#print axioms GoncharovCut.Coalgebra.poly_mem
#print axioms GoncharovCut.Coalgebra.initial_zero
