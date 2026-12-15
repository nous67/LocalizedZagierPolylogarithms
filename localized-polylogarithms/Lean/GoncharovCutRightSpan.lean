import GoncharovCutDynkin
import GoncharovCutRetraction
import GoncharovCutGrading

/-!
# Right-nested dual brackets as sums of scalar word evaluations

The same vectors in the same slots work across an arbitrary family of
words of fixed positive length. Only linearity of the tensor-valued map
is used. A second form allows the leaf tests to factor through any given
map into a space of letters.
-/
noncomputable section
open scoped TensorProduct
namespace GoncharovCut

set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 280000

variable {I A V W U : Type*} [AddCommGroup V] [Module ℚ V]

private def prepend (x : U) (u : ℕ → U) : ℕ → U
  | 0 => x
  | n+1 => u n

private theorem wordValue_prepend (g : I → A → U → ℚ) (x : U) (u : ℕ → U)
    (w : List (I × A)) (s : ℕ) :
    wordValue (fun i a l => g i a (prepend x u l)) w (s+1) =
      wordValue (fun i a l => g i a (u l)) w s := by
  induction w generalizing s with
  | nil => rfl
  | cons z w ih => rw [wordValue,wordValue,ih]; rfl

theorem rightNorm_span_of_eval (d : V →ₗ[ℚ] V ⊗[ℚ] V) (f : I → A → Module.Dual ℚ V)
    (j : ℕ) (w : W → List (I × A)) (hw : ∀ y, (w y).length = j+1) (x : V)
    (g : I → A → U → ℚ) (p : V → U) (hp : ∀ i a z, f i a z = g i a (p z)) :
    (fun y => rightNorm (dualBracket d) f (w y) x) ∈
      Submodule.span ℚ (Set.range fun (u : ℕ → U) (y : W) =>
        wordValue (fun i a l => g i a (u l)) (w y) 0) := by
  induction j generalizing w x with
  | zero =>
    apply Submodule.subset_span
    refine ⟨fun _ => p x, ?_⟩
    funext y
    obtain ⟨z,hz⟩ := List.length_eq_one_iff.mp (hw y)
    simp [hz,wordValue,rightNorm,hp]
  | succ j ih =>
    let S := Submodule.span ℚ (Set.range fun (u : ℕ → U) (y : W) =>
      wordValue (fun i a l => g i a (u l)) (w y) 0)
    have hn (y : W) : w y ≠ [] := by
      intro h
      have he := hw y
      rw [h,List.length_nil] at he
      omega
    let hd := fun y => (w y).head (hn y)
    let t := fun y => (w y).tail
    have hcons (y : W) : hd y :: t y = w y := List.cons_head_tail (hn y)
    have ht (y : W) : (t y).length = j+1 := by
      simpa only [List.length_cons,Nat.succ.injEq] using
        ((congrArg List.length (hcons y)).trans (hw y))
    let first := fun y => f (hd y).1 (hd y).2
    let rest := fun y => rightNorm (dualBracket d) f (t y)
    let pair := fun (z : V ⊗[ℚ] V) (y : W) =>
      TensorProduct.dualDistrib ℚ V V (first y ⊗ₜ[ℚ] rest y) z
    have he : (fun y => rightNorm (dualBracket d) f (w y) x) = pair (d x) := by
      funext y
      have hempty : (t y).isEmpty = false := by
        have h := ht y
        cases e : t y with
        | nil => rw [e,List.length_nil] at h; omega
        | cons => rfl
      rw [← hcons y,rightNorm,hempty,if_neg (by decide)]
      rfl
    rw [he]
    suffices hall : ∀ z, pair z ∈ S from hall (d x)
    intro z
    induction z using TensorProduct.induction_on with
    | zero =>
      have hz : pair 0 = 0 := by funext y; exact map_zero _
      rw [hz]
      exact S.zero_mem
    | add a b ha hb =>
      have hab : pair (a+b) = pair a + pair b := by funext y; exact map_add _ _ _
      rw [hab]
      exact S.add_mem ha hb
    | tmul a b =>
      let H : (W → ℚ) →ₗ[ℚ] (W → ℚ) :=
        LinearMap.mul ℚ (W → ℚ) (fun y => first y a)
      have hle : Submodule.span ℚ (Set.range fun (u : ℕ → U) (y : W) =>
          wordValue (fun i a l => g i a (u l)) (t y) 0) ≤ S.comap H := by
        apply Submodule.span_le.mpr
        rintro _ ⟨u,rfl⟩
        apply Submodule.subset_span
        refine ⟨prepend (p a) u,?_⟩
        funext y
        change wordValue (fun i z l => g i z (prepend (p a) u l)) (w y) 0 =
          f (hd y).1 (hd y).2 a * wordValue (fun i z l => g i z (u l)) (t y) 0
        rw [← hcons y,wordValue,wordValue_prepend,hp]
        rfl
      exact hle (ih t ht b)

theorem rightNorm_span (d : V →ₗ[ℚ] V ⊗[ℚ] V) (f : I → A → Module.Dual ℚ V)
    (j : ℕ) (w : W → List (I × A)) (hw : ∀ y, (w y).length = j+1) (x : V) :
    (fun y => rightNorm (dualBracket d) f (w y) x) ∈
      Submodule.span ℚ (Set.range fun (u : ℕ → V) (y : W) =>
        wordValue (fun i a l => f i a (u l)) (w y) 0) :=
  rightNorm_span_of_eval d f j w hw x (fun i a z => f i a z) id (fun _ _ _ => rfl)

end GoncharovCut
#print axioms GoncharovCut.rightNorm_span_of_eval
#print axioms GoncharovCut.rightNorm_span
