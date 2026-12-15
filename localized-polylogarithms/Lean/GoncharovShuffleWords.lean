import GoncharovCutDepth
import GoncharovCutShuffle

/-!
# Based tensor words and their evaluations on homogeneous bracket trees

Use the disjoint union of bases of the graded letter spaces as alphabet.
The free space of lists of fixed length and weight is the based tensor
space in that bidegree. No finite-dimensionality of a letter space is used.
-/
noncomputable section
open DepthLift
open scoped Classical
namespace GoncharovCut.Shuffle
set_option maxHeartbeats 3600000
set_option synthInstance.maxHeartbeats 320000
set_option maxRecDepth 2400

variable {I A β : Type*}
abbrev Free (β : Type*) := List β →₀ ℚ

def pureWord (r : List β) : Free β := Finsupp.single r 1

variable (wt : I → ℕ) (deg : β → I) (n k : ℕ)

def Good (r : List β) : Prop := r.length = k ∧ (r.map (wt ∘ deg)).sum = n

def part : Submodule ℚ (Free β) :=
  Submodule.span ℚ {z | ∃ r : List β, Good wt deg n k r ∧ pureWord r = z}

theorem pure_mem (r : List β) (hr : Good wt deg n k r) :
    pureWord r ∈ part wt deg n k := Submodule.subset_span ⟨r,hr,rfl⟩

variable (φ : (I × A) → β → ℚ)

def readTree (t : Tree I A) : Free β →ₗ[ℚ] ℚ :=
  Finsupp.linearCombination ℚ (fun r => t.expand (fun w => pairing φ w r))

theorem readTree_pure (t : Tree I A) (r : List β) :
    readTree φ t (pureWord r) = t.expand (fun w => pairing φ w r) := by
  rw [pureWord,readTree,Finsupp.linearCombination_single,one_smul]

def readPart : Free β →ₗ[ℚ] Target A wt n k :=
  LinearMap.pi fun t => readTree φ t.val

theorem readPart_apply (t : {t : Tree I A // t.size = k ∧ t.mass wt = n}) (z : Free β) :
    readPart wt n k φ z t = readTree φ t.val z := rfl

theorem readPart_pure (t : {t : Tree I A // t.size = k ∧ t.mass wt = n}) (r : List β) :
    readPart wt n k φ (pureWord r) t = t.val.expand (fun w => pairing φ w r) :=
  readTree_pure φ t.val r

section Columns
variable [Fintype I] [DecidableEq I]
    {K : I → Type*} [∀ i, AddCommGroup (K i)] [∀ i, Module ℚ (K i)]
    (v : ∀ i, A → Module.Dual ℚ (K i)) (col : β → ∀ i, K i)

def test (u : I × A) (b : β) : ℚ := v u.1 u.2 (col b u.1)

theorem readPart_ofFn (b : Fin k → β) :
    readPart wt n k (test v col) (pureWord (List.ofFn b)) =
      DepthLift.projectWord wt n (word wt v n k) (fun j => col (b j)) := by
  let u : ℕ → ∀ i, K i := fun j => (List.ofFn b)[j]?.elim 0 col
  have hu (j : Fin k) : u j.val = col (b j) := by
    simp [u,List.getElem?_ofFn,j.isLt]
  have he : sequence (test v col) (List.ofFn b) = fun i a j => v i a (u j i) := by
    funext i a j
    unfold sequence u
    cases (List.ofFn b)[j]? <;> simp [test]
  rw [show (fun j => col (b j)) = (fun j : Fin k => u j.val) from funext fun j => (hu j).symm,
    ← expansion_word wt n k v u]
  funext t
  rw [readPart_pure,expansion_apply wt n k (fun w => wordValue (fun i a j => v i a (u j i)) w 0)]
  apply t.val.expand_congr
  intro w hw
  rw [← he]
  exact (wordValue_pairing (test v col) w [] (List.ofFn b)
    (hw.trans (t.property.1.trans (List.length_ofFn.symm)))).symm

variable {ι : I → Type*} (bs : ∀ i, Module.Basis (ι i) ℚ (K i))

def letter (b : Σ i, ι i) : ∀ i, K i := Pi.single b.1 (bs b.1 b.2)

omit [Fintype I] in
theorem test_graded (i : I) (a : A) (b : Σ i, ι i)
    (h : test v (letter bs) (i,a) b ≠ 0) : i = b.1 := by
  by_contra hn
  exact h (by simp [test,letter,Pi.single_eq_of_ne hn])

omit [Fintype I] in
theorem dual_letters (hv : ∀ i, Function.Surjective (v i)) (b : Σ i, ι i) :
    ∃ u : I × A, ∀ c : Σ i, ι i, test v (letter bs) u c = if b = c then 1 else 0 := by
  obtain ⟨i,b⟩ := b
  obtain ⟨a,ha⟩ := hv i ((bs i).coord b)
  refine ⟨(i,a),?_⟩
  rintro ⟨j,c⟩
  by_cases h : i = j
  · subst j
    simp [test,letter,ha,Module.Basis.coord_apply,Finsupp.single_apply,eq_comm]
  · have hne : (⟨i,b⟩ : Σ i, ι i) ≠ ⟨j,c⟩ := fun e => h (congrArg Sigma.fst e)
    rw [if_neg hne]
    simp [test,letter,Pi.single_eq_of_ne h]

theorem letter_span : Submodule.span ℚ (Set.range (letter bs)) = ⊤ := by
  let S := Submodule.span ℚ (Set.range (letter bs))
  have h (i : I) (x : K i) : Pi.single i x ∈ S := by
    let f : K i →ₗ[ℚ] ∀ j, K j := LinearMap.single ℚ K i
    have hi : Submodule.span ℚ (Set.range (bs i)) ≤ S.comap f := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨j,rfl⟩
      exact Submodule.subset_span ⟨⟨i,j⟩,rfl⟩
    exact hi (show x ∈ Submodule.span ℚ (Set.range (bs i)) by rw [(bs i).span_eq]; trivial)
  apply top_unique
  intro x _
  have hx : (∑ i, Pi.single i (x i) : ∀ i, K i) = x := by
    funext j
    rw [Finset.sum_apply,Finset.sum_eq_single j]
    · rw [Pi.single_eq_same]
    · intro i _ hne
      exact Pi.single_eq_of_ne hne.symm _
    · simp
  rw [← hx]
  exact S.sum_mem fun i _ => h i (x i)
end Columns
end GoncharovCut.Shuffle
#print axioms GoncharovCut.Shuffle.readPart_ofFn
#print axioms GoncharovCut.Shuffle.dual_letters
#print axioms GoncharovCut.Shuffle.letter_span
