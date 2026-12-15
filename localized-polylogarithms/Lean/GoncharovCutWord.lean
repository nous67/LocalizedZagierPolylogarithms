import GoncharovCutTree

/-!
# Multilinear words evaluated on homogeneous bracket trees

For each weight pattern, construct a word whose values on all bracket
tests are the two ordered products at a node, with opposite signs.
The letter spaces can depend on weight and need not be finite dimensional.
-/

noncomputable section
namespace GoncharovCut
open Function
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 160000

variable {p q k : ℕ}

private theorem separated (i : Fin p) (j : Fin q) : i.castAdd q ≠ j.natAdd p := by
  intro h
  have h' : i.val = p + j.val := congrArg Fin.val h
  omega

private theorem right_inj (p q : ℕ) : Injective (Fin.natAdd p : Fin q → Fin (p+q)) := by
  intro i j h
  exact Fin.ext (Nat.add_left_cancel (show p + i.val = p + j.val from congrArg Fin.val h))

/-- Multiply two multilinear forms on disjoint consecutive intervals. -/
def concatForm (V : Fin (p+q) → Type*) [∀ i, AddCommGroup (V i)] [∀ i, Module ℚ (V i)]
    (f : MultilinearMap ℚ (fun j : Fin p => V (j.castAdd q)) ℚ)
    (g : MultilinearMap ℚ (fun j : Fin q => V (j.natAdd p)) ℚ) :
    MultilinearMap ℚ V ℚ where
  toFun x := f (fun j => x (j.castAdd q)) * g (fun j => x (j.natAdd p))
  map_update_add' := by
    intro inst x i
    cases i using Fin.addCases with
    | left j =>
      intro a b
      simp only [update_comp_eq_of_injective' x (Fin.castAdd_injective p q) j,
        update_comp_eq_of_forall_ne' x _ (fun l => (separated j l).symm),
        MultilinearMap.map_update_add, add_mul]
    | right j =>
      intro a b
      simp only [update_comp_eq_of_injective' x (right_inj p q) j,
        update_comp_eq_of_forall_ne' x _ (fun l => separated l j),
        MultilinearMap.map_update_add, mul_add]
  map_update_smul' := by
    intro inst x i
    cases i using Fin.addCases with
    | left j =>
      intro c a
      simp only [update_comp_eq_of_injective' x (Fin.castAdd_injective p q) j,
        update_comp_eq_of_forall_ne' x _ (fun l => (separated j l).symm),
        MultilinearMap.map_update_smul, smul_mul_assoc]
    | right j =>
      intro c a
      simp only [update_comp_eq_of_injective' x (right_inj p q) j,
        update_comp_eq_of_forall_ne' x _ (fun l => separated l j),
        MultilinearMap.map_update_smul, mul_smul_comm]

variable {I A : Type*}
    {K : I → Type*} [∀ i, AddCommGroup (K i)] [∀ i, Module ℚ (K i)]

private theorem concat_exists (e : p+q = k)
    (f : (ℕ → ∀ i, K i) → ℕ → (Fin p → I) → ℚ)
    (g : (ℕ → ∀ i, K i) → ℕ → (Fin q → I) → ℚ)
    (hf : ∀ m, ∃ B : MultilinearMap ℚ (fun j : Fin p => K (m j)) ℚ,
      ∀ u s, B (fun j => u (s+j.val) (m j)) = f u s m)
    (hg : ∀ m, ∃ B : MultilinearMap ℚ (fun j : Fin q => K (m j)) ℚ,
      ∀ u s, B (fun j => u (s+j.val) (m j)) = g u s m)
    (m : Fin k → I) :
    ∃ B : MultilinearMap ℚ (fun j => K (m j)) ℚ, ∀ (u : ℕ → ∀ i, K i) (s : ℕ),
      B (fun j => u (s+j.val) (m j)) = cat e (f u s) (g u (s+p)) m := by
  subst k
  obtain ⟨F,hF⟩ := hf (fun j => m (j.castAdd q))
  obtain ⟨G,hG⟩ := hg (fun j => m (j.natAdd p))
  refine ⟨concatForm (fun j => K (m j)) F G, fun u s => ?_⟩
  change F (fun j => u (s+j.val) (m (j.castAdd q))) *
      G (fun j => u (s+(p+j.val)) (m (j.natAdd p))) = _
  simp only [← Nat.add_assoc, hF, hG]
  rfl

/-- Functions on homogeneous tests of weight n and length k. -/
abbrev Target (A : Type*) (wt : I → ℕ) (n k : ℕ) :=
  {t : Tree I A // t.size = k ∧ t.mass wt = n} → ℚ

variable [DecidableEq I] (wt : I → ℕ) (v : ∀ i, A → Module.Dual ℚ (K i))

theorem Tree.form_exists (t : Tree I A) (m : Fin t.size → I) :
    ∃ B : MultilinearMap ℚ (fun j => K (m j)) ℚ, ∀ (u : ℕ → ∀ i, K i) (s : ℕ),
      B (fun j => u (s+j.val) (m j)) = t.pair (fun i a j => v i a (u j i)) s m := by
  induction t with
  | leaf i a =>
    by_cases he : m = fun _ => i
    · subst m
      let F : MultilinearMap ℚ (fun _ : Fin 1 => K i) ℚ :=
        { toFun := fun x => v i a (x 0)
          map_update_add' := by
            intro inst x j y z
            rw [Subsingleton.elim j 0]
            simp
          map_update_smul' := by
            intro inst x j c y
            rw [Subsingleton.elim j 0]
            simp }
      refine ⟨F, fun u s => ?_⟩
      rw [pair, if_pos rfl]
      rfl
    · exact ⟨0, fun u s => by rw [pair, if_neg he]; rfl⟩
  | node l r hl hr =>
    let ev := fun (t : Tree I A) (u : ℕ → ∀ i, K i) =>
      t.pair (fun i a j => v i a (u j i))
    obtain ⟨F,hF⟩ := concat_exists (show l.size+r.size = (node l r).size from rfl)
      (ev l) (ev r) hl hr m
    obtain ⟨G,hG⟩ := concat_exists (show r.size+l.size = (node l r).size from Nat.add_comm _ _)
      (ev r) (ev l) hr hl m
    refine ⟨F-G, fun u s => ?_⟩
    rw [MultilinearMap.sub_apply, hF, hG, pair]

def Tree.form (t : Tree I A) (m : Fin t.size → I) :
    MultilinearMap ℚ (fun j => K (m j)) ℚ :=
  Classical.choose (t.form_exists v m)

theorem Tree.form_apply (t : Tree I A) (m : Fin t.size → I) (u : ℕ → ∀ i, K i) (s : ℕ) :
    t.form v m (fun j => u (s+j.val) (m j)) =
      t.pair (fun i a j => v i a (u j i)) s m :=
  Classical.choose_spec (t.form_exists v m) u s

private def Tree.formAt (t : Tree I A) (h : t.size = k) (m : Fin k → I) :
    MultilinearMap ℚ (fun j => K (m j)) ℚ := by
  subst k
  exact t.form v m

/-- A homogeneous word in the concrete target of functions on tree tests. -/
def word (n k : ℕ) (m : Fin k → I) :
    MultilinearMap ℚ (fun j => K (m j)) (Target A wt n k) :=
  MultilinearMap.pi fun t => t.val.formAt v t.property.1 m

theorem word_apply (n : ℕ) (t : Tree I A) (h : t.mass wt = n)
    (m : Fin t.size → I) (u : ℕ → ∀ i, K i) :
    word wt v n t.size m (fun j => u j.val (m j)) ⟨t,rfl,h⟩ =
      t.pair (fun i a j => v i a (u j i)) 0 m := by
  simpa only [Nat.zero_add] using t.form_apply v m u 0

theorem projectWord_apply [Fintype I] (n : ℕ) (t : Tree I A) (h : t.mass wt = n)
    (u : ℕ → ∀ i, K i) :
    DepthLift.projectWord wt n (word wt v n t.size) (fun j => u j.val) ⟨t,rfl,h⟩ =
      t.value (fun i a j => v i a (u j i)) 0 := by
  rw [DepthLift.projectWord_apply, Finset.sum_apply]
  refine Eq.trans ?_ (t.project wt (fun i a j => v i a (u j i)) 0 n h.symm)
  exact Finset.sum_congr rfl fun m _ => word_apply wt v n t h m u

end GoncharovCut

#print axioms GoncharovCut.word_apply
#print axioms GoncharovCut.projectWord_apply
