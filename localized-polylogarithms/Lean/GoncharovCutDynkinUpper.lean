import GoncharovCutDynkin
import GoncharovCutWord
import GoncharovCutLift

/-!
# Recovering the upper word condition from right-nested brackets

In a fixed weight and length the signed associative expansion maps functions
on ordinary words to functions on all bracket trees. It takes elementary
tensor evaluations to projected words. By the Dynkin--Specht--Wever identity,
it also takes the right-nested bracket to the cut times its length.
-/

noncomputable section
namespace GoncharovCut
open scoped TensorProduct
set_option maxHeartbeats 2800000
set_option synthInstance.maxHeartbeats 240000
set_option maxRecDepth 2200

variable {I A : Type*}

/-- An ordinary word with fixed length k and total weight n. -/
abbrev Words (A : Type*) (wt : I → ℕ) (n k : ℕ) :=
  {w : List (I × A) // w.length = k ∧ (w.map (fun z => wt z.1)).sum = n}

theorem Tree.expand_congr_weight {U : Type*} [AddCommGroup U] (wt : I → ℕ)
    (t : Tree I A) (F G : List (I × A) → U)
    (h : ∀ w, w.length = t.size → (w.map (fun z => wt z.1)).sum = t.mass wt → F w = G w) :
    t.expand F = t.expand G := by
  induction t generalizing F G with
  | leaf i a => exact h [(i,a)] rfl (by simp [mass])
  | node l r hl hr =>
    rw [expand,expand]
    refine congrArg₂ (· - ·)
      (hl _ _ fun p hp hp' => hr _ _ fun q hq hq' => h _ ?_ ?_)
      (hr _ _ fun q hq hq' => hl _ _ fun p hp hp' => h _ ?_ ?_)
    · rw [List.length_append,hp,hq,size]
    · rw [List.map_append,List.sum_append,hp',hq',mass]
    · rw [List.length_append,hp,hq,size,Nat.add_comm]
    · rw [List.map_append,List.sum_append,hp',hq',mass,Nat.add_comm]

theorem Tree.expand_add (t : Tree I A) (F G : List (I × A) → ℚ) :
    t.expand (fun w => F w + G w) = t.expand F + t.expand G := by
  induction t generalizing F G with
  | leaf => rfl
  | node l r hl hr =>
    simp only [expand,hl,hr]
    abel

def Tree.expandLinear (t : Tree I A) : (List (I × A) → ℚ) →ₗ[ℚ] ℚ where
  toFun F := t.expand F
  map_add' := t.expand_add
  map_smul' a F := t.expand_map (AddMonoidHom.mk' (fun x : ℚ => a * x) (mul_add a)) F

variable (wt : I → ℕ) (n k : ℕ)

private def extendWords : (Words A wt n k → ℚ) →ₗ[ℚ] (List (I × A) → ℚ) where
  toFun F w := if h : w.length = k ∧ (w.map (fun z => wt z.1)).sum = n then F ⟨w,h⟩ else 0
  map_add' := by intro F G; funext w; simp only [Pi.add_apply]; split <;> simp
  map_smul' := by intro a F; funext w; simp only [Pi.smul_apply]; split <;> simp

def expansion : (Words A wt n k → ℚ) →ₗ[ℚ] Target A wt n k :=
  LinearMap.pi fun t => t.val.expandLinear.comp (extendWords wt n k)

theorem expansion_apply (F : List (I × A) → ℚ)
    (t : {t : Tree I A // t.size = k ∧ t.mass wt = n}) :
    expansion wt n k (fun w => F w.val) t = t.val.expand F := by
  apply t.val.expand_congr_weight wt
  intro w hw hm
  change (if h : w.length = k ∧ (w.map (fun z => wt z.1)).sum = n then F w else 0) = _
  rw [dif_pos ⟨hw.trans t.property.1,hm.trans t.property.2⟩]

section
variable [Fintype I] [DecidableEq I]
    {K : I → Type*} [∀ i, AddCommGroup (K i)] [∀ i, Module ℚ (K i)]
    (v : ∀ i, A → Module.Dual ℚ (K i))

theorem expansion_word (u : ℕ → ∀ i, K i) :
    expansion wt n k (fun w => wordValue (fun i a l => v i a (u l i)) w.val 0) =
      DepthLift.projectWord wt n (word wt v n k) (fun j => u j.val) := by
  funext t
  obtain ⟨t,ht,hm⟩ := t
  subst k
  rw [expansion_apply wt n _ (fun w => wordValue (fun i a l => v i a (u l i)) w 0)]
  exact (t.expand_value _ 0).trans (projectWord_apply wt v n t hm u).symm

theorem expansion_span (z : Words A wt n k → ℚ)
    (hz : z ∈ Submodule.span ℚ (Set.range (fun (u : ℕ → ∀ i, K i)
      (w : Words A wt n k) => wordValue (fun i a l => v i a (u l i)) w.val 0))) :
    expansion wt n k z ∈ DepthLift.wordSpace wt n (word wt v n k) := by
  let S := DepthLift.wordSpace wt n (word wt v n k)
  suffices h : Submodule.span ℚ (Set.range (fun (u : ℕ → ∀ i, K i)
      (w : Words A wt n k) => wordValue (fun i a l => v i a (u l i)) w.val 0)) ≤
      S.comap (expansion wt n k) from h hz
  apply Submodule.span_le.mpr
  rintro _ ⟨u,rfl⟩
  change expansion wt n k (fun w => wordValue (fun i a l => v i a (u l i)) w.val 0) ∈ S
  rw [expansion_word,DepthLift.projectWord_apply]
  exact S.sum_mem fun m hm => Submodule.subset_span ⟨m,hm,(fun i => u i.val (m i)),rfl⟩

end

variable {F V : Type*} [Field F] [AddCommGroup V] [Module ℚ V]

theorem dualBracket_add_right (d : V →ₗ[ℚ] V ⊗[ℚ] V) (a b c : Module.Dual ℚ V) :
    dualBracket d a (b+c) = dualBracket d a b + dualBracket d a c := by
  ext x
  simp [dualBracket,TensorProduct.tmul_add]

namespace Coalgebra

variable (B : Coalgebra F V) (f : I → A → Module.Dual ℚ V) (X : Submodule ℚ V)
    (hs : ∀ a b, dualBracket B.d a b = -dualBracket B.d b a)
    (hj : ∀ a b c, dualBracket B.d a (dualBracket B.d b c) =
      dualBracket B.d (dualBracket B.d a b) c + dualBracket B.d b (dualBracket B.d a c))

theorem evalLie_bracket (t : Tree I A) :
    t.evalLie (dualBracket B.d) f = B.bracket f t := by
  induction t with
  | leaf => rfl
  | node l r hl hr => rw [Tree.evalLie,hl,hr,bracket]

include hs hj in
theorem expansion_atLength (x : X) :
    expansion wt n k (fun w => rightNorm (dualBracket B.d) f w.val x.val) =
      (k : ℚ) • B.atLength wt f X n k x := by
  funext t
  rw [expansion_apply wt n k (fun w => rightNorm (dualBracket B.d) f w x.val)]
  let E : Module.Dual ℚ V →+ ℚ := AddMonoidHom.mk' (fun a => a x.val) (by intros; rfl)
  refine Eq.trans (t.val.expand_map E (rightNorm (dualBracket B.d) f)) ?_
  rw [Tree.dynkin _ _ (dualBracket_add_right B.d) hs hj, B.evalLie_bracket f, map_nsmul,
    t.property.1,nsmul_eq_mul]
  rfl

variable [Fintype I] [DecidableEq I]
    {K : I → Type*} [∀ i, AddCommGroup (K i)] [∀ i, Module ℚ (K i)]
    (v : ∀ i, A → Module.Dual ℚ (K i))

include hs hj in
theorem upper_of_rightNorm (x : X) (j : ℕ)
    (h : (fun w : Words A wt n (j+1) => rightNorm (dualBracket B.d) f w.val x.val) ∈
      Submodule.span ℚ (Set.range (fun (u : ℕ → ∀ i, K i) (w : Words A wt n (j+1)) =>
        wordValue (fun i a l => v i a (u l i)) w.val 0))) :
    B.cut wt f X n j x ∈ DepthLift.wordSpace wt n (word wt v n (j+1)) := by
  have he := expansion_span wt n (j+1) v _ h
  rw [expansion_atLength wt n (j+1) B f X hs hj x] at he
  exact (Submodule.smul_mem_iff _ (show ((j+1:ℕ) : ℚ) ≠ 0 by positivity)).mp he

end Coalgebra
end GoncharovCut

#print axioms GoncharovCut.Coalgebra.upper_of_rightNorm
#print axioms GoncharovCut.Coalgebra.expansion_atLength
#print axioms GoncharovCut.expansion_span
