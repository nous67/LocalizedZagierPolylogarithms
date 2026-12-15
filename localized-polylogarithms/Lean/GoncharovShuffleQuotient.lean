import GoncharovShuffleSeparation
import GoncharovDepthReduction

/-!
# The Lie word space in fixed length and weight

Here the quotient is defined by shuffle sums themselves. Its basis
alphabet is arbitrary. The evaluation equivalence identifies it with
the concrete target of the depth theorem, and so also shows that
changing that alphabet preserves the resulting vector space.
-/
noncomputable section
open scoped Classical
open DepthLift
namespace GoncharovCut.Shuffle
set_option maxHeartbeats 4600000
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 720
set_option maxRecDepth 3000

variable {I A β : Type*} (wt : I → ℕ) (deg : β → I) (n k : ℕ)

abbrev LieWords := (part wt deg n k) ⧸
  (relations wt deg n k).comap (part wt deg n k).subtype

variable (φ : (I × A) → β → ℚ)
    (hg : ∀ i a b, φ (i,a) b ≠ 0 → i = deg b)
    (hd : ∀ b, ∃ a, ∀ c, φ a c = if b = c then 1 else 0)

include hg hd in
theorem kernel (hk : 0 < k) :
    (relations wt deg n k).comap (part wt deg n k).subtype =
      LinearMap.ker ((readPart wt n k φ).domRestrict (part wt deg n k)) := by
  ext z
  rw [LinearMap.mem_ker]
  exact (separation wt deg n k φ hg hd hk z.val z.property).symm

include hg in
theorem readPart_other (r : List β) (h : ¬ Good wt deg n k r) :
    readPart wt n k φ (pureWord r) = 0 := by
  funext t
  rw [readPart_pure]
  change _ = (0 : ℚ)
  by_contra hn
  have he := t.val.pairing_support wt deg φ hg r hn
  exact h ⟨he.1.symm.trans t.property.1,he.2.symm.trans t.property.2⟩

section Graded
variable [Fintype I] [DecidableEq I]
    {K : I → Type*} [∀ i, AddCommGroup (K i)] [∀ i, Module ℚ (K i)]
    (v : ∀ i, A → Module.Dual ℚ (K i))
    {ι : I → Type*} (bs : ∀ i, Module.Basis (ι i) ℚ (K i))

theorem readPart_range :
    Submodule.map (readPart wt n k (test v (letter bs)))
      (part wt Sigma.fst n k) = wordSpace wt n (word wt v n k) := by
  rw [← diagonal_span wt n (letter bs) (letter_span bs) (word wt v n k)]
  apply le_antisymm
  · rw [part,Submodule.map_span]
    apply Submodule.span_le.mpr
    rintro _ ⟨_,⟨r,hr,rfl⟩,rfl⟩
    obtain ⟨hl,_⟩ := hr
    subst k
    apply Submodule.subset_span
    exact ⟨r.get, (readPart_ofFn wt n r.length v (letter bs) r.get).symm.trans
      (by rw [List.ofFn_get])⟩
  · apply Submodule.span_le.mpr
    rintro _ ⟨a,rfl⟩
    change DepthLift.projectWord wt n (word wt v n k) (fun j => letter bs (a j)) ∈ _
    rw [← readPart_ofFn wt n k v (letter bs) a]
    by_cases h : Good wt Sigma.fst n k (List.ofFn a)
    · exact ⟨_,pure_mem wt Sigma.fst n k _ h,rfl⟩
    · rw [readPart_other wt Sigma.fst n k _ (test_graded v bs) _ h]
      exact Submodule.zero_mem _

/-- The isomorphism is induced by evaluation of words against signed
bracket expansions. Every homogeneous basis is allowed. -/
def wordEquiv (hv : ∀ i, Function.Surjective (v i)) (hk : 0 < k) :
    LieWords wt (Sigma.fst (β := ι)) n k ≃ₗ[ℚ] wordSpace wt n (word wt v n k) :=
  let f := (readPart wt n k (test v (letter bs))).domRestrict (part wt Sigma.fst n k)
  (Submodule.quotEquivOfEq _ _ (kernel wt Sigma.fst n k _ (test_graded v bs)
      (by
        intro b
        obtain ⟨a,ha⟩ := dual_letters v bs hv b
        refine ⟨a,fun c => ?_⟩
        rw [ha]
        by_cases e : b = c <;> simp [e]) hk)).trans
    (f.quotKerEquivRange.trans
      (LinearEquiv.ofEq _ _ (by rw [LinearMap.range_domRestrict,readPart_range])))

theorem wordEquiv_mk (hv : ∀ i, Function.Surjective (v i)) (hk : 0 < k)
    (z : part wt (Sigma.fst (β := ι)) n k) :
    (wordEquiv wt n k v bs hv hk (Submodule.Quotient.mk z)).val =
      readPart wt n k (test v (letter bs)) z.val := by
  rfl

end Graded
end GoncharovCut.Shuffle
#print axioms GoncharovCut.Shuffle.kernel
#print axioms GoncharovCut.Shuffle.readPart_range
#print axioms GoncharovCut.Shuffle.wordEquiv
#print axioms GoncharovCut.Shuffle.wordEquiv_mk
