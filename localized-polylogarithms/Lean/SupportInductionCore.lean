import SupportInductionRep

/-!
# Descending through all maximal supports

At each stage rewrite all terms with maximal cardinality on the same
original cube. Additions take place only after proving the local
difference identities, so the separate interpolation orders may differ.
-/

noncomputable section
open Finset Metric Filter SupportTensor SupportDifference
open scoped Topology Classical
namespace SupportInduction
set_option maxHeartbeats 1500000

variable {I D J : Type} [Fintype I] [Fintype D] [Fintype J] [DecidableEq I]

def Reduces (I D : Type) [Fintype I] [Fintype D] [DecidableEq I] (r : ℝ) : Prop :=
  ∀ (T : Finset I) (m : ℕ), T.card = m+1 →
    ∀ (f : Space I D → ℝ), Piece T r f → ∀ M : ℕ,
    (∀ x ∈ ball 0 r, ∀ᶠ p : Space I D × Space I D in 𝓝 (x,0),
      product (pureMoves T p.2 (M+1)) f p.1 = 0) → Column r m f

variable (w : Space I D → J → ℝ) (ok : Space I D → Prop) (r : ℝ)
    (n : ℕ) (g : J → Space I D → ℝ)

omit [DecidableEq I] in
theorem base_case (hbase : Base w ok r) (rep : Rep r 0 g)
    (he : ∀ x ∈ ball 0 r, ok x → ∑ j, w x j * g j x = 0) :
    ∀ x ∈ ball 0 r, ∀ j, g j x = 0 := by
  obtain ⟨f,hf,hg⟩ := rep
  have heq (x) (hx : x ∈ ball 0 r) (j) : g j x = f ∅ j x := by
    simpa using hg x hx j
  have h : ∀ x ∈ ball 0 r, ok x → ∑ j, w x j * f ∅ j x = 0 := by
    intro x hx ho
    simp_rw [← heq x hx]
    exact he x hx ho
  exact fun x hx j => (heq x hx j).trans (hbase _ (hf ∅) h x hx j)

theorem descend (hred : Reduces I D r) (helim : Elim w ok r n)
    {m : ℕ} (hm : m+1 ≤ n) (rep : Rep r (m+1) g)
    (he : ∀ x ∈ ball 0 r, ok x → ∑ j, w x j * g j x = 0) :
    Rep r m g := by
  obtain ⟨f,hf,hg⟩ := rep
  have hcol (T : Finset I) (hT : T ∈ supports I (m+1)) (j : J) : Column r m (f T j) := by
    have hle := mem_supports.mp hT
    by_cases hsmall : T.card ≤ m
    · exact Column.piece (hf T j) hsmall
    have hcard : T.card = m+1 := by omega
    have hz : ∀ x ∈ ball 0 r, ok x →
        ∑ j, w x j * (∑ U ∈ supports I T.card, f U j x) = 0 := by
      intro x hx ho
      simp_rw [hcard,← hg x hx]
      exact he x hx ho
    obtain ⟨M,hM⟩ := helim T (by omega) (hle.trans hm) f hf hz j
    exact hred T m hcard (f T j) (hf T j) M hM
  apply Rep.of_columns
  intro j
  apply (Column.sum (supports I (m+1)) (fun T => f T j) (fun T hT => hcol T hT j)).congr
  intro x hx
  rw [Finset.sum_apply]
  exact hg x hx j

theorem zero_of_reduce (hred : Reduces I D r) (hbase : Base w ok r) (helim : Elim w ok r n)
    (rep : Rep r n g) (he : ∀ x ∈ ball 0 r, ok x → ∑ j, w x j * g j x = 0) :
    ∀ x ∈ ball 0 r, ∀ j, g j x = 0 := by
  suffices h : ∀ m, m ≤ n → Rep r m g → ∀ x ∈ ball 0 r, ∀ j, g j x = 0 from
    h n le_rfl rep
  intro m
  induction m with
  | zero => exact fun _ hrep => base_case w ok r g hbase hrep he
  | succ m ih =>
    intro hm hrep
    exact ih (by omega) (descend w ok r n g hred helim hm hrep he)

end SupportInduction
#print axioms SupportInduction.base_case
#print axioms SupportInduction.descend
#print axioms SupportInduction.zero_of_reduce
