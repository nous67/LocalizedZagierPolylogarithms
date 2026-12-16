import CommonPrimes
import CommonGeneration

/-!
Proposition 3.1 implies column independence, with the exact height
exponent and the whole list of primes. The final theorem keeps the
motivic test evaluations, dimension and graded algebra inputs explicit.
-/
open Filter Module
open ArithmeticLocalization
open scoped Classical
noncomputable section
namespace CommonPrimeCutoff.Padding
set_option maxHeartbeats 1300000
variable {ι : Type} {X B n : ℕ}

variable {J : Type} [Fintype J] {η C : ℝ} {r : ℕ}

abbrev Region (X n r : ℕ) (η : ℝ) := Points X (X ^ exponent n r) η

def testValue (w : ℚ → J → ℝ) (S : Finset (Bracket (Primes X)))
    (T : J → Finset (Primes X →₀ ℕ)) (x : ℚ) :=
  value S T (orders (@prime X) x ∘ Sum.inl) (orders (@prime X) x ∘ Sum.inr) (w x)

/-- The fixed-cutoff rank statement with arbitrary lists of columns
of total degree at most n. -/
def RankAt (X n r : ℕ) (η : ℝ) (w : ℚ → J → ℝ) : Prop :=
  ∀ (S : Finset (Bracket (Primes X))), (∀ b ∈ S, (b.tail.sum fun _ d => d) ≤ n-2) →
    ∀ (T : J → Finset (Primes X →₀ ℕ)), (∀ j, ∀ d ∈ T j, (d.sum fun _ e => e) ≤ n) →
      ∀ c : Column S T → ℝ,
        (∀ a : Region X n r η, ∑ i, c i * testValue w S T a.val i = 0) → c = 0

theorem rank_eventually (hn : 2 ≤ n) (r : ℕ) (hC : 0 < C) :
    ∀ᶠ X : ℕ in atTop, ∀ (η : ℝ) (w : ℚ → J → ℝ),
      RestrictionAt X n r C η w → RankAt X n r η w := by
  filter_upwards [paired_eventually (J := J) n r C hC] with X hX
  intro η w hg S hs T ht c h
  apply full_rank_paired (@prime X) (fun a : Region X n r η => a.val)
    (fun a => w a.val) (n-2) _ S hs T _ c h
  · rw [Nat.sub_add_cancel hn]
    exact hX η w hg
  · rw [Nat.sub_add_cancel hn]
    exact ht

variable {A : Type} [CommRing A] [Algebra ℚ A]

/-- The sign of a test may be absorbed into its linear functional.
All pieces use the same argument set and the same odd period rows. -/
theorem generate_at {w : ℚ → J → ℝ} (hr : RankAt X n r η w)
    (piece : ℕ → Submodule ℚ A) (G : Set A) (hg : G ⊆ {x | ∃ k ≤ n, x ∈ piece k})
    (low : ∀ k ≤ 1, ∀ x ∈ piece k, x ∈ Algebra.adjoin ℚ G)
    {Q : ℕ → Type} [∀ k, AddCommGroup (Q k)] [∀ k, Module ℚ (Q k)]
    [∀ k, FiniteDimensional ℚ (Q k)]
    (q : ∀ k, piece k →ₗ[ℚ] Q k)
    (ker : ∀ k, 2 ≤ k → k ≤ n → ∀ x : piece k, q k x = 0 → x.val ∈ decomposable piece k)
    (u : ∀ k, Region X n r η → piece k) (hu : ∀ k, 2 ≤ k → k ≤ n → ∀ a, (u k a).val ∈ G)
    (S : ℕ → Finset (Bracket (Primes X))) (T : ℕ → J → Finset (Primes X →₀ ℕ))
    (hs : ∀ k, 2 ≤ k → k ≤ n → ∀ b ∈ S k, (b.tail.sum fun _ d => d) ≤ n-2)
    (ht : ∀ k, 2 ≤ k → k ≤ n → ∀ j, ∀ d ∈ T k j, (d.sum fun _ e => e) ≤ n)
    (φ : ∀ k, Column (S k) (T k) → Q k →ₗ[ℚ] ℝ)
    (dim : ∀ k, 2 ≤ k → k ≤ n → finrank ℚ (Q k) ≤ Fintype.card (Column (S k) (T k)))
    (test : ∀ k, 2 ≤ k → k ≤ n → ∀ a i,
      φ k i (q k (u k a)) = testValue w (S k) (T k) a.val i) :
    Algebra.adjoin ℚ G = through piece n := by
  refine generate (I := fun k => Column (S k) (T k)) (X := fun _ => Region X n r η)
    piece G hg low q ker u hu φ dim ?_
  intro k hk hkn c hc
  apply hr (S k) (hs k hk hkn) (T k) (ht k hk hkn) c
  intro a
  simpa only [test k hk hkn] using hc a

end CommonPrimeCutoff.Padding
#print axioms CommonPrimeCutoff.Padding.rank_eventually
#print axioms CommonPrimeCutoff.Padding.generate_at
