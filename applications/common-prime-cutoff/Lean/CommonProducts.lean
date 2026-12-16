import CommonPoints

/-! Products on a finite Cartesian grid, with concrete p-adic orders.
Each position has one of the three block labels. -/
open ArithmeticLocalization
open scoped Classical
noncomputable section
namespace CommonPrimeCutoff.Padding
set_option maxHeartbeats 1300000
variable {ι : Type} {X B n : ℕ}

variable {p : ι → ℕ} {P : Finset ι}

structure Products (p : ι → ℕ) (P : Finset ι) (X : ℕ) where
  I : Type
  B : Type
  m₀ : I → B
  blocks : Fin 3 → Finset I
  factor : I → B → ℕ
  smooth : ∀ i b, Smooth X (factor i b)
  avoid : ∀ i b k, k ∈ P → ¬ p k ∣ factor i b

namespace Products
variable (G : Products p P X)

def prod (m : G.I → G.B) (j : Fin 3) := ∏ i ∈ G.blocks j, G.factor i (m i)

theorem prod_smooth (m : G.I → G.B) (j : Fin 3) : Smooth X (G.prod m j) :=
  Smooth.prod _ fun _ _ => G.smooth _ _

theorem val_prod (m : G.I → G.B) (j : Fin 3) (q : ℕ) (hq : q.Prime) :
    val q (G.prod m j) = ∑ i ∈ G.blocks j, val q (G.factor i (m i)) := by
  simp only [val,padicValRat.of_nat,← Nat.factorization_def _ hq,prod,
    Nat.factorization_prod_apply (fun i _ => (G.smooth i (m i)).1.ne')]
  push_cast
  rfl

theorem avoids (hp : ∀ i, (p i).Prime) (m : G.I → G.B) (k : ι) (hk : k ∈ P)
    (j : Fin 3) : val (p k) (G.prod m j) = 0 := by
  rw [G.val_prod m j _ (hp k)]
  apply Finset.sum_eq_zero
  intro i _
  rw [val,padicValRat.of_nat,padicValNat.eq_zero_of_not_dvd (G.avoid _ _ k hk)]
  simp

theorem low_val (q : ℕ) (hq : q.Prime) (j : Fin 3) (c : ℝ) :
    Low 1 (fun m : G.I → G.B => c * val q (G.prod m j)) := by
  simp_rw [G.val_prod _ j q hq,Finset.mul_sum]
  apply Low.sum
  intro i _
  exact Low.localTerm {i} (by simp) _ (fun x y h => by rw [h i (by simp)])

def weight (a : Fin 3 → ℕ) (m : G.I → G.B) : Point ι := shift p (G.prod m) + shift p a

theorem low_weight (hp : ∀ i, (p i).Prime) (a : Fin 3 → ℕ) (k : ι ⊕ ι) :
    Low 1 (fun m => G.weight a m k) := by
  have h (i : ι) (j : Fin 3) (c : ℝ) :
      Low 1 (fun m => (val (p i) (G.prod m j) - val (p i) (G.prod m 2)) + c) := by
    have hc : Low 1 (fun _ : G.I → G.B => c) := .localTerm ∅ (by simp) _ (by simp)
    simpa only [one_mul,neg_one_mul,sub_eq_add_neg] using
      ((G.low_val (p i) (hp i) j 1).add (G.low_val (p i) (hp i) 2 (-1))).add hc
  cases k with
  | inl i => exact h i 0 (shift p a (.inl i))
  | inr i => exact h i 1 (shift p a (.inr i))

def term (a : Fin 3 → ℕ) (m : G.I → G.B) (j : Fin 3) := a j * G.prod m j

def arg (a : Fin 3 → ℕ) (m : G.I → G.B) : ℚ := (G.term a m 0:ℚ) / G.term a m 2

def Solution (a : Fin 3 → ℕ) (η : ℝ) (m : G.I → G.B) : Prop :=
  G.term a m 0 + G.term a m 1 = G.term a m 2 ∧ |(G.arg a m:ℝ) - 1/2| < η

theorem agree (hp : ∀ i, (p i).Prime) (a : Fin 3 → ℕ) (ha : ∀ j, 0 < a j)
    (m : G.I → G.B) (x : ℚ) (hx : x = G.arg a m)
    (hx' : 1-x = (G.term a m 1:ℚ) / G.term a m 2) :
    G.weight a m = orders p x := by
  have h (i : ι) (j : Fin 3) :
      (padicValRat (p i) ((G.term a m j:ℚ) / G.term a m 2) : ℝ) =
        (val (p i) (G.prod m j) - val (p i) (G.prod m 2)) +
          (val (p i) (a j) - val (p i) (a 2)) := by
    letI : Fact (p i).Prime := ⟨hp i⟩
    have hn (l : Fin 3) : (a l:ℚ) ≠ 0 := by exact_mod_cast (ha l).ne'
    have hv (l : Fin 3) : (G.prod m l:ℚ) ≠ 0 := by exact_mod_cast (G.prod_smooth m l).1.ne'
    simp only [term,Nat.cast_mul,val]
    rw [padicValRat.div (mul_ne_zero (hn j) (hv j)) (mul_ne_zero (hn 2) (hv 2)),
      padicValRat.mul (hn j) (hv j),padicValRat.mul (hn 2) (hv 2)]
    push_cast
    ring
  funext k
  cases k with
  | inl i => rw [hx]; exact (h i 0).symm
  | inr i =>
    change _ = (padicValRat (p i) (1-x) : ℝ)
    rw [hx']
    exact (h i 1).symm

end Products
end CommonPrimeCutoff.Padding
#print axioms CommonPrimeCutoff.Padding.Products.avoids
#print axioms CommonPrimeCutoff.Padding.Products.low_weight
#print axioms CommonPrimeCutoff.Padding.Products.agree
