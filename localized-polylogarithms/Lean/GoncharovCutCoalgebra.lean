import GoncharovCutBlock
import GoncharovCutRetraction

/-!
# The cyclic identity in a vector space of correlators over a field

The structure below only uses data on one correlator at a time, including
the single truncated cobracket. Iterated brackets are constructed here.
Indices label positions, and may map to equal field elements.
-/
noncomputable section
open Finset
open scoped TensorProduct
namespace GoncharovCut
set_option maxHeartbeats 2900000
set_option synthInstance.maxHeartbeats 240000

variable {I A F V : Type*} [Field F] [AddCommGroup V] [Module ℚ V]

def label (e : ℕ → Fˣ) : Vertex → F
  | none => 0
  | some j => e j

def readList (e : ℕ → Fˣ) (L : List Vertex) := L.map (label e)

structure Coalgebra (F V : Type*) [Field F] [AddCommGroup V] [Module ℚ V] where
  cor : List F → V
  d : V →ₗ[ℚ] V ⊗[ℚ] V
  cyclic : ∀ L j, cor (L.rotate j) = cor L
  scale : ∀ (c : Fˣ) L, 3 ≤ L.length → cor (L.map (fun x => (c:F) * x)) = cor L
  sparse : ∀ (e : ℕ → Fˣ) L, nz L < 2 → cor (readList e L) = 0
  split : ∀ (e : ℕ → Fˣ) L, d (cor (readList e L)) =
    ∑ j ∈ range L.length, ∑ a ∈ Icc 2 (L.length-3),
      (cor (readList e (left L j a)) ⊗ₜ[ℚ] cor (readList e (right L j a)) -
        cor (readList e (right L j a)) ⊗ₜ[ℚ] cor (readList e (left L j a)))

namespace Coalgebra
variable (B : Coalgebra F V) (wt : I → ℕ) (f : I → A → Module.Dual ℚ V)

def Graded : Prop := ∀ i a (L : List F), L.length ≠ wt i+1 → f i a (B.cor L) = 0

def bracket : Tree I A → Module.Dual ℚ V
  | .leaf i a => f i a
  | .node l r => dualBracket B.d (bracket l) (bracket r)

def eval (e : ℕ → Fˣ) (i : I) (a : A) (L : List Vertex) : ℚ :=
  f i a (B.cor (readList e L))

theorem circular (e : ℕ → Fˣ) (i : I) (a : A) (L : List Vertex) (j : ℕ) :
    B.eval f e i a (L.rotate j) = B.eval f e i a L := by
  simp only [eval,readList,List.map_rotate,B.cyclic]

theorem bracket_cor (hg : B.Graded wt f) (e : ℕ → Fˣ) (t : Tree I A) (L : List Vertex) :
    B.bracket f t (B.cor (readList e L)) = C wt (B.eval f e) t L := by
  induction t generalizing L with
  | leaf i a =>
    simp only [bracket,C]
    by_cases hl : L.length = wt i+1
    · by_cases h : 2 ≤ nz L
      · rw [if_pos ⟨hl,h⟩]; rfl
      · rw [if_neg (fun he => h he.2),B.sparse e L (lt_of_not_ge h),map_zero]
    · rw [if_neg (fun he => hl he.1)]
      exact hg i a _ (by simpa [readList] using hl)
  | node l r hl hr =>
    simp only [bracket,dualBracket,LinearMap.comp_apply,B.split,C,oriented]
    rw [← sum_sub_distrib,map_sum]
    apply sum_congr rfl
    intro j _
    rw [← sum_sub_distrib,map_sum]
    apply sum_congr rfl
    intro a _
    rw [map_sub, TensorProduct.dualDistrib_apply,TensorProduct.dualDistrib_apply,hl,hr,hl,hr]
    ring

def poly (n : ℕ) (x : F) := -B.cor (1 :: (List.replicate (n-1) 0 ++ [x]))

def path (z : ℕ → Fˣ) : ℕ → Fˣ
  | 0 => 1
  | s+1 => path z s / z s

theorem normalize (z : ℕ → Fˣ) (s n : ℕ) (hn : 2 ≤ n) :
    -B.cor (readList (path z) (block s 1 n)) = B.poly n (z s) := by
  let a := path z s
  let b := path z (s+1)
  have hb : (↑b⁻¹ : F) * (a:F) = (z s:F) := by
    rw [← Units.val_mul]
    have h : b⁻¹ * a = z s := by
      change (path z s / z s)⁻¹ * path z s = z s
      simp [div_eq_mul_inv,mul_assoc]
    rw [h]
  have he : readList (path z) (block s 1 n) =
      (a:F) :: (b:F) :: List.replicate (n-1) (0:F) := by
    simp [readList, block, List.range_succ,label,a,b]
  rw [he,← B.scale b⁻¹ _ (by simp; omega),List.map_cons,List.map_cons,List.map_replicate,
    hb,← Units.val_mul, inv_mul_cancel, Units.val_one,mul_zero,poly]
  have ht := B.cyclic ((z s:F) :: 1 :: List.replicate (n-1) (0:F)) 1
  rw [List.rotate_cons_succ,List.rotate_zero,List.cons_append] at ht
  rw [ht]

theorem on_letters (hw : ∀ i, 2 ≤ wt i) (z : ℕ → Fˣ) :
    letters wt (B.eval f (path z)) =
      fun i a s => f i a (B.poly (wt i) (z s)) := by
  funext i a s
  rw [← B.normalize z s (wt i) (hw i),map_neg]
  rfl

theorem tree_formula (hw : ∀ i, 2 ≤ wt i) (hg : B.Graded wt f)
    (z : ℕ → Fˣ) (t : Tree I A) (s : ℕ) :
    B.bracket f t (-B.cor (readList (path z) (block s t.size (t.mass wt)))) =
      t.value (fun i a j => f i a (B.poly (wt i) (z j))) s := by
  rw [map_neg,B.bracket_cor wt f hg,block_value wt hw _ (B.circular f _),B.on_letters wt f hw]

end Coalgebra
end GoncharovCut
#print axioms GoncharovCut.Coalgebra.bracket_cor
#print axioms GoncharovCut.Coalgebra.normalize
#print axioms GoncharovCut.Coalgebra.tree_formula
