import CommonTriple

/-! Valuations of the integer coefficients give exactly the translations
of the two interpolation boxes. -/
open ArithmeticLocalization
open scoped Classical
noncomputable section
namespace CommonPrimeCutoff.Padding
set_option maxHeartbeats 1300000
variable {ι : Type} {X B n : ℕ}

variable {p : ι → ℕ}

def tag : Branch → Fin 3
  | .first => 0
  | .second => 1
  | .denominator => 2

def val (q a : ℕ) : ℝ := (padicValRat q (a:ℚ) : ℝ)

def shift (p : ι → ℕ) (a : Fin 3 → ℕ) : Point ι :=
  Sum.elim (fun i => val (p i) (a 0) - val (p i) (a 2))
    (fun i => val (p i) (a 1) - val (p i) (a 2))

def aux (r : Fin 3 ↪ ι) (j : Fin 3) (i : ι) (v : Fin 3 → ℝ) :=
  if i = r j then v j else 0

def padMap (r : Fin 3 ↪ ι) : (Fin 3 → ℝ) →ₗ[ℝ] Point ι where
  toFun v := Sum.elim (fun i => aux r 0 i v - aux r 2 i v)
    (fun i => aux r 1 i v - aux r 2 i v)
  map_add' v w := by
    funext k; cases k <;> simp [aux] <;> split_ifs <;> ring
  map_smul' c v := by
    funext k; cases k <;> simp [aux] <;> split_ifs <;> ring

theorem prime_power (hp : ∀ i, (p i).Prime) (hinj : Function.Injective p)
    (i k : ι) (e : ℕ) :
    (p k ^ e).factorization (p i) = if i = k then e else 0 := by
  rw [Nat.factorization_pow,(hp k).factorization]
  by_cases h : i = k
  · subst k; simp
  · simp [hinj.ne h,h]

theorem val_triple (hp : ∀ i, (p i).Prime) (hinj : Function.Injective p)
    (t : Finset ι) (r : Fin 3 ↪ ι) (s : ι → Fin 3) (u : ι → ℕ) (v : Fin 3 → ℕ)
    (i : ι) (j : Fin 3) :
    val (p i) (triple p t r s u v j) =
      (if i ∈ t ∧ s i = j then (u i:ℝ) else 0) + aux r j i (fun l => v l) := by
  have h : (base p t s u j).factorization (p i) =
      if i ∈ t ∧ s i = j then u i else 0 := by
    unfold base
    rw [Nat.factorization_prod_apply (fun k _ => pow_ne_zero _ (hp k).ne_zero)]
    simp only [prime_power hp hinj,Finset.sum_ite_eq,Finset.mem_filter]
  rw [val,padicValRat.of_nat,← Nat.factorization_def _ (hp i),triple,
    Nat.factorization_mul (base_pos hp t s u j).ne' (pow_ne_zero _ (hp _).ne_zero),
    Finsupp.add_apply,h,prime_power hp hinj]
  unfold aux
  split_ifs <;> push_cast <;> ring

theorem shift_triple [Fintype ι] (hp : ∀ i, (p i).Prime) (hinj : Function.Injective p)
    (t : Finset ι) (r : Fin 3 ↪ ι) (b : ι → Branch) (u : ι → ℕ) (v : Fin 3 → ℕ) :
    shift p (triple p t r (tag ∘ b) u v) =
      directions Finset.univ t b (Sum.elim (fun i => u i) (fun i => u i)) +
      padMap r (fun j => v j) := by
  funext k
  cases k with
  | inl i | inr i =>
    by_cases h : i ∈ t <;> cases e : b i <;>
      simp [shift,val_triple hp hinj,padMap,directions,flatten,coords,h,e,tag,along] <;>
      ring

end CommonPrimeCutoff.Padding
#print axioms CommonPrimeCutoff.Padding.val_triple
#print axioms CommonPrimeCutoff.Padding.shift_triple
