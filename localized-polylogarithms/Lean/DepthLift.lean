import Mathlib.LinearAlgebra.Multilinear.Basic
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Algebra.Field.Rat
import Mathlib.Tactic.Choose

/-!
# Lifting homogeneous words of arbitrary length

Fix the total weight n. An alphabet is a finite collection of graded vector
spaces K i. Its simultaneous letters are vectors in the product of these spaces.
A word in inhomogeneous letters is projected onto total weight n before use.
No dimension bound on the individual spaces, or on the number of labels, is needed.

The input word maps are multilinear, so they can already take values modulo
shuffles. No claim is made here that a particular correlator satisfies the
required cut formula. The theorem deduces homogeneous lifts and the depth
filtration from this formula, the span of simultaneous letters, and the
inclusion of the top cut of the kernel in the homogeneous word space.
-/

noncomputable section
namespace DepthLift
open Finset

variable {X Y V A : Type*} [AddCommGroup X] [Module ℚ X]
    [AddCommGroup Y] [Module ℚ Y] [AddCommGroup V] [Module ℚ V]
    {k : ℕ}

/-- Expand each of the finitely many slots independently in a family
of spanning vectors. This also works if the family is infinite. -/
theorem expand_slots (u : A → V) (hs : Submodule.span ℚ (Set.range u) = ⊤)
    (B : MultilinearMap ℚ (fun _ : Fin k => V) Y) (M : Submodule ℚ Y)
    (h : ∀ a : Fin k → A, B (fun i => u (a i)) ∈ M)
    (z : Fin k → V) : B z ∈ M := by
  classical
  have ha (i : Fin k) : z i ∈ Submodule.span ℚ (Set.range u) := by
    rw [hs]
    exact Submodule.mem_top
  choose c hc using fun i => Finsupp.mem_span_range_iff_exists_finsupp.mp (ha i)
  have hz : z = fun i => ∑ j ∈ (c i).support, (c i j) • u j := by
    funext i
    exact (hc i).symm
  rw [hz, B.map_sum_finset (α := fun _ => A) (fun i j => (c i j) • u j)
    (fun i => (c i).support)]
  refine M.sum_mem fun r _ => ?_
  rw [B.map_smul_univ (fun i => c i (r i)) (fun i => u (r i))]
  exact M.smul_mem _ (h r)

variable {I : Type*} [Fintype I] [DecidableEq I]
    {K : I → Type*} [∀ i, AddCommGroup (K i)] [∀ i, Module ℚ (K i)]

/-- Weight patterns, for instance I = Fin (n-1), wt i = i.val + 2. -/
def patterns (wt : I → ℕ) (n k : ℕ) : Finset (Fin k → I) :=
  univ.filter fun m => ∑ i, wt (m i) = n

/-- The homogeneous part in weight n of the word in k diagonal vectors. -/
def projectWord (wt : I → ℕ) (n : ℕ)
    (B : ∀ m : Fin k → I, MultilinearMap ℚ (fun i => K (m i)) Y) :
    MultilinearMap ℚ (fun _ : Fin k => ∀ j, K j) Y :=
  ∑ m ∈ patterns wt n k, (B m).compLinearMap
    (fun i => LinearMap.proj (R := ℚ) (φ := K) (m i))

omit [DecidableEq I] in
theorem projectWord_apply (wt : I → ℕ) (n : ℕ)
    (B : ∀ m : Fin k → I, MultilinearMap ℚ (fun i => K (m i)) Y)
    (v : Fin k → ∀ j, K j) :
    projectWord wt n B v =
      ∑ m ∈ patterns wt n k, B m (fun i => v i (m i)) := by
  simp only [projectWord, MultilinearMap.sum_apply, MultilinearMap.compLinearMap_apply,
    LinearMap.proj_apply]

/-- Placing one homogeneous vector in each slot kills all other patterns. -/
theorem projectWord_single (wt : I → ℕ) (n : ℕ)
    (B : ∀ m : Fin k → I, MultilinearMap ℚ (fun i => K (m i)) Y)
    (m : Fin k → I) (hm : m ∈ patterns wt n k) (v : ∀ i, K (m i)) :
    projectWord wt n B (fun i => Pi.single (m i) (v i)) = B m v := by
  rw [projectWord_apply, Finset.sum_eq_single_of_mem m hm]
  · simp only [Pi.single_eq_same]
  · intro m' _ hne
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
    exact (B m').map_coord_zero i (Pi.single_eq_of_ne hi (v i))

/-- Abstract homogeneous Lie word subspace in the ambient cut target. -/
def wordSpace (wt : I → ℕ) (n : ℕ)
    (B : ∀ m : Fin k → I, MultilinearMap ℚ (fun i => K (m i)) Y) : Submodule ℚ Y :=
  Submodule.span ℚ {y | ∃ m ∈ patterns wt n k, ∃ v, B m v = y}

/-- Exact span identity for the diagonal words. Each individual monomial
can be isolated without a choice of basis, even with repeated weights. -/
theorem diagonal_span (wt : I → ℕ) (n : ℕ)
    (u : A → ∀ j, K j) (hs : Submodule.span ℚ (Set.range u) = ⊤)
    (B : ∀ m : Fin k → I, MultilinearMap ℚ (fun i => K (m i)) Y) :
    Submodule.span ℚ (Set.range (fun a : Fin k → A =>
      projectWord wt n B (fun i => u (a i)))) = wordSpace wt n B := by
  apply le_antisymm
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨a, rfl⟩
    change projectWord wt n B (fun i => u (a i)) ∈ wordSpace wt n B
    rw [projectWord_apply]
    refine (wordSpace wt n B).sum_mem fun m hm => ?_
    unfold wordSpace
    exact Submodule.subset_span ⟨m, hm, (fun i => u (a i) (m i)), rfl⟩
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨m, hm, v, rfl⟩
    rw [← projectWord_single wt n B m hm v]
    apply expand_slots u hs (projectWord wt n B)
    intro a
    apply Submodule.subset_span
    exact ⟨a, rfl⟩

/-- If words with diagonal inputs have specified lifts, then their whole
homogeneous word space is the image of the span of the lifts. -/
theorem image_lifts (wt : I → ℕ) (n : ℕ)
    (u : A → ∀ j, K j) (hs : Submodule.span ℚ (Set.range u) = ⊤)
    (B : ∀ m : Fin k → I, MultilinearMap ℚ (fun i => K (m i)) Y)
    (cut : X →ₗ[ℚ] Y) (lift : (Fin k → A) → X)
    (h : ∀ a, cut (lift a) = ∑ m ∈ patterns wt n k, B m (fun i => u (a i) (m i))) :
    Submodule.map cut (Submodule.span ℚ (Set.range lift)) = wordSpace wt n B := by
  rw [Submodule.map_span, ← Set.range_comp, ← diagonal_span wt n u hs B]
  have hf : cut ∘ lift = fun a => projectWord wt n B (fun i => u (a i)) := by
    funext a
    simpa only [Function.comp_apply, projectWord_apply] using h a
  rw [hf]

variable {T : ℕ → Type*} [∀ j, AddCommGroup (T j)] [∀ j, Module ℚ (T j)]

/-- The filtered step. It suffices to hit the image of the kernel at the next
level. No splitting, finite dimension or compatibility of bases is required. -/
theorem filtered_descent (D : ℕ → Submodule ℚ X) (hmono : Monotone D)
    (cut : ∀ j, X →ₗ[ℚ] T j) (hzero : LinearMap.ker (cut 0) = ⊥)
    (hupper : ∀ j, D j ≤ LinearMap.ker (cut j))
    (hlower : ∀ j, Submodule.map (cut j) (LinearMap.ker (cut (j+1))) ≤
      Submodule.map (cut j) (D (j+1))) (j : ℕ) :
    D j = LinearMap.ker (cut j) := by
  induction j with
  | zero => exact le_antisymm (hupper _) (by rw [hzero]; exact bot_le)
  | succ j ih =>
    apply le_antisymm (hupper _)
    intro x hx
    obtain ⟨y,hy,he⟩ := Submodule.mem_map.mp
      (hlower j (Submodule.mem_map.mpr ⟨x,hx,rfl⟩))
    have hxy : x - y ∈ D j := by
      rw [ih, LinearMap.mem_ker, map_sub, he, sub_self]
    simpa only [sub_add_cancel] using (D (j+1)).add_mem (hmono (Nat.le_succ j) hxy) hy

/-- Depth equals the iterated-cut kernel for every length; the preceding
cut on that depth has precisely the expected homogeneous word image.
For total weight n, D j is depth j, cut j the length-(j+1) iterated cut.
The four structural inputs are cut 0 injective, D j in the cut kernel,
the upper bound by homogeneous words on the preceding cut, and lifts of
the *diagonal* words. There is no homogeneous surjectivity hypothesis. -/
theorem depth_eq_kernel (wt : I → ℕ) (n : ℕ)
    (u : A → ∀ j, K j) (hs : Submodule.span ℚ (Set.range u) = ⊤)
    (D : ℕ → Submodule ℚ X) (hmono : Monotone D)
    (cut : ∀ j, X →ₗ[ℚ] T j) (hzero : LinearMap.ker (cut 0) = ⊥)
    (B : ∀ j (m : Fin (j+1) → I), MultilinearMap ℚ (fun i => K (m i)) (T j))
    (lift : ∀ j, (Fin (j+1) → A) → X)
    (hupper : ∀ j, D j ≤ LinearMap.ker (cut j))
    (hwords : ∀ j, Submodule.map (cut j) (LinearMap.ker (cut (j+1))) ≤
        wordSpace wt n (B j))
    (hmem : ∀ j a, lift j a ∈ D (j+1))
    (hcut : ∀ j a, cut j (lift j a) =
      ∑ m ∈ patterns wt n (j+1), B j m (fun i => u (a i) (m i))) (k : ℕ) :
    D k = LinearMap.ker (cut k) ∧
    Submodule.map (cut k) (D (k+1)) = wordSpace wt n (B k) := by
  have reaches (j : ℕ) : wordSpace wt n (B j) ≤ Submodule.map (cut j) (D (j+1)) := by
    rw [← image_lifts wt n u hs (B j) (cut j) (lift j) (hcut j)]
    apply Submodule.map_mono
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨a, rfl⟩
    exact hmem j a
  exact ⟨filtered_descent D hmono cut hzero hupper
      (fun j => (hwords j).trans (reaches j)) k,
    le_antisymm ((Submodule.map_mono (hupper (k+1))).trans (hwords k)) (reaches k)⟩


/-- The induced isomorphism on an associated graded piece. For P = D k
and Q = D (k+1), the input equalities are exactly depth_eq_kernel. -/
def gradedEquiv (P Q : Submodule ℚ X) (f : X →ₗ[ℚ] Y) (W : Submodule ℚ Y)
    (he : P = LinearMap.ker f ∧ Submodule.map f Q = W) :
    (Q ⧸ P.comap Q.subtype) ≃ₗ[ℚ] W :=
  (Submodule.quotEquivOfEq _ _
      (show P.comap Q.subtype = LinearMap.ker (f.domRestrict Q)
        by rw [LinearMap.ker_domRestrict, he.1])).trans
    ((f.domRestrict Q).quotKerEquivRange.trans
      (LinearEquiv.ofEq _ _ (by rw [LinearMap.range_domRestrict, he.2])))

end DepthLift
#print axioms DepthLift.gradedEquiv
#print axioms DepthLift.expand_slots
#print axioms DepthLift.diagonal_span
#print axioms DepthLift.image_lifts
#print axioms DepthLift.filtered_descent
#print axioms DepthLift.depth_eq_kernel
