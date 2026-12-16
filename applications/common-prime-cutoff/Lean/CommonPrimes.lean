import CommonHeight
import Mathlib.NumberTheory.PrimeCounting

/-! Index the coordinates by all primes up to X, and use the first
n+3 primes to balance the triples. -/
open Filter
open ArithmeticLocalization
open scoped Classical
noncomputable section
namespace CommonPrimeCutoff.Padding
set_option maxHeartbeats 1300000
variable {ι : Type} {X B n : ℕ}

abbrev Primes (X : ℕ) := ↥((Finset.range (X+1)).filter Nat.Prime)

def prime (i : Primes X) : ℕ := i.val

theorem prime_prime (i : Primes X) : (prime i).Prime := (Finset.mem_filter.mp i.property).2

theorem prime_le (i : Primes X) : prime i ≤ X :=
  Nat.le_of_lt_succ (Finset.mem_range.mp (Finset.mem_filter.mp i.property).1)

theorem prime_inj (X : ℕ) : Function.Injective (@prime X) := fun _ _ h => Subtype.ext h

def bound (n : ℕ) := Nat.nth Nat.Prime (n+2)

theorem stock (n : ℕ) (hX : bound n ≤ X) :
    ∃ (R : Finset (Primes X)) (d : Primes X), n + 3 ≤ R.card ∧
      (∀ i ∈ R, prime i ≤ bound n) ∧ prime d = 2 ∧ d ∈ R := by
  have h (j : Fin (n+3)) : Nat.nth Nat.Prime j ≤ bound n :=
    (Nat.nth_strictMono Nat.infinite_setOf_prime).monotone (by omega)
  let f : Fin (n+3) → Primes X := fun j =>
    ⟨Nat.nth Nat.Prime j,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr
      (Nat.lt_succ_of_le ((h j).trans hX)),Nat.prime_nth_prime _⟩⟩
  have hf : Function.Injective f := by
    intro a b e
    exact Fin.ext ((Nat.nth_strictMono Nat.infinite_setOf_prime).injective (congrArg prime e))
  refine ⟨Finset.univ.image f,f 0,?_,?_,Nat.nth_prime_zero_eq_two,Finset.mem_image_of_mem _ (by simp)⟩
  · simp [Finset.card_image_of_injective _ hf]
  · intro i hi
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hi
    exact h j

variable {J : Type} [Fintype J] {H : ℕ} {η : ℝ} {w : ℚ → J → ℝ}

theorem common_paired (hX : bound n ≤ X)
    (h : CommonGrid (@prime X) w X (bound n) n H η) :
    PairedGrids (samples (@prime X) w X H η) n := by
  obtain ⟨R,d,hR,hB,hd,hdR⟩ := stock n hX
  have hx : 1 < X := (Nat.prime_nth_prime _).one_lt.trans_le hX
  exact paired hx prime_prime (prime_inj X) prime_le R hR hB hd hdR
    (h.bounded prime_prime prime_le)

/-- Uniform restriction and product size in the variables of §3.
The upper bound on the third product suffices. -/
def RestrictionAt (X n r : ℕ) (C η : ℝ) (w : ℚ → J → ℝ) : Prop :=
  ∀ P : Finset (Primes X), P.card ≤ n+3 →
    ∃ G : Products (@prime X) P X,
      (∀ m, (G.prod m 2:ℝ) ≤ C * size X ^ r) ∧
      ∀ a, Admissible (@prime X) P X (bound n) n a → G.Restricts n η w a

/-- All sufficiently large X satisfying the restriction hypothesis
give the padded grids on the actual set of rational points. -/
theorem paired_eventually (n r : ℕ) (C : ℝ) (hC : 0 < C) :
    ∀ᶠ X : ℕ in atTop, ∀ (η : ℝ) (w : ℚ → J → ℝ), RestrictionAt X n r C η w →
      PairedGrids (samples (@prime X) w X (X ^ exponent n r) η) n := by
  filter_upwards [eventually_ge_atTop (bound n),height_cap (bound n) n r
    (Nat.prime_nth_prime _).pos C hC] with X hX hH
  intro η w hr
  apply common_paired hX
  intro P hP
  obtain ⟨G,hG,h⟩ := hr P hP
  exact ⟨G,fun m => hH _ (hG m),h⟩

end CommonPrimeCutoff.Padding
#print axioms CommonPrimeCutoff.Padding.stock
#print axioms CommonPrimeCutoff.Padding.common_paired
#print axioms CommonPrimeCutoff.Padding.paired_eventually
