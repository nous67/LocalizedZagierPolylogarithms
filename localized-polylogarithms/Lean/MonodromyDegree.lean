import Mathlib

/-!
# Monodromy as a commutator of algebra automorphisms

Single loops at 0 and 1 are the analytic input. The argument computes
the effect of their powers for every integer, including negative winding,
and passes to the weighted polynomial relation. The polynomial and grid
lemmas are adapted from WeightFive.Monodromy and WeightFive.AllMonodromy.
-/

noncomputable section
namespace MonodromyDegree

def increment (a L : ℂ) (s : ℕ) (n : ℤ) : ℂ :=
  -a / ((s - 1).factorial : ℂ) * ((L + a * n) ^ (s - 1) - L ^ (s - 1))

def triangular (a L : ℂ) (w : ℕ → ℕ → ℂ) (m : ℕ) (n : ℤ) : ℂ :=
  ∑ j ∈ Finset.range m, w m j * increment a L (m - j) n

def zagierWeights (u : ℂ) (d : ℕ → ℂ) (m j : ℕ) : ℂ :=
  d m * (2 ^ j * (bernoulli j : ℂ) / (j.factorial : ℂ) * u ^ j)

def period : ℂ := 2 * (Real.pi : ℂ) * Complex.I

theorem period_ne_zero : period ≠ 0 :=
  mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
    Complex.I_ne_zero

section Polynomial

open MvPolynomial

variable {ι κ : Type*}

/-- An independent winding number for each logarithm. -/
def translated (z : ι → ℂ) (k : ι → ℤ) (i : ι) := z i + period * k i

theorem translated_zero (z : ι → ℂ) (P : MvPolynomial ι ℂ)
    (h : ∀ k, eval (translated z k) P = 0) : P = 0 := by
  let s := fun i => Set.range (fun n : ℤ => z i + period * n)
  have hs : ∀ i, (s i).Infinite := by
    intro i
    apply Set.infinite_range_of_injective
    intro n m he
    exact Int.cast_injective (mul_left_cancel₀ period_ne_zero (add_left_cancel he))
  apply MvPolynomial.funext_set s hs
  intro x hx
  choose k hk using fun i => hx i (Set.mem_univ i)
  have he : translated z k = x := funext hk
  rw [map_zero, ← he, h]

/-- The free totals `t` vary on a box of infinite sides. At each `t`, the
other coordinates run through an independently translated logarithm grid.
Its origin `z t` need not depend polynomially on the free totals. -/
theorem grid_zero (T : κ → Set ℂ) (hT : ∀ i, (T i).Infinite)
    (z : (κ → ℂ) → ι → ℂ) (P : MvPolynomial (κ ⊕ ι) ℂ)
    (h : ∀ t ∈ Set.pi Set.univ T, ∀ k, eval (Sum.elim t (translated (z t) k)) P = 0) :
    P = 0 := by
  let s : κ ⊕ ι → Set ℂ := Sum.elim T (fun _ => Set.univ)
  have hs : ∀ i, (s i).Infinite := by
    rintro (i | i)
    · exact hT i
    · exact Set.infinite_univ
  apply MvPolynomial.funext_set s hs
  intro x hx
  let t := fun i => x (.inl i)
  have ht : t ∈ Set.pi Set.univ T := fun i _ => hx (.inl i) (Set.mem_univ _)
  let f : κ ⊕ ι → MvPolynomial ι ℂ := Sum.elim (C ∘ t) X
  have he (u : ι → ℂ) : eval u (eval₂ C f P) = eval (Sum.elim t u) P := by
    rw [← eval_assoc]
    have heq : eval u ∘ f = Sum.elim t u := by
      funext i
      cases i <;> simp [f]
    rw [heq]
  have hp := translated_zero (z t) (eval₂ C f P) (fun k => by rw [he, h t ht k])
  have ex : Sum.elim t (fun i => x (.inr i)) = x := by
    funext i
    cases i <;> rfl
  have hev := he (fun i => x (.inr i))
  rw [hp, ex, map_zero] at hev
  rw [map_zero, hev]

end Polynomial

open Polynomial
/-- Polynomial representing the increment of a single polylogarithm. -/
def delta (a L : ℂ) (s : ℕ) : ℂ[X] :=
  C (-a / ((s - 1).factorial : ℂ)) * ((C L + C a * X) ^ (s - 1) - C (L ^ (s - 1)))

/-- Polynomial representing a triangular correction at weight m. -/
def row (a L : ℂ) (w : ℕ → ℕ → ℂ) (m : ℕ) : ℂ[X] :=
  ∑ j ∈ Finset.range m, C (w m j) * delta a L (m - j)

@[simp] theorem eval_delta (a L : ℂ) (s : ℕ) (n : ℤ) :
    (delta a L s).eval (n : ℂ) = increment a L s n := by
  simp [delta, increment]

@[simp] theorem eval_row (a L : ℂ) (w : ℕ → ℕ → ℂ) (m : ℕ) (n : ℤ) :
    (row a L w m).eval (n : ℂ) = triangular a L w m n := by
  simp [row, eval_finset_sum, triangular]

private theorem affine_bound (a L : ℂ) : (C L + C a * X).natDegree ≤ 1 :=
  (natDegree_add_le _ _).trans (max_le (by simp) ((natDegree_C_mul_le _ _).trans (by simp)))

theorem delta_bound (a L : ℂ) (s : ℕ) : (delta a L s).natDegree ≤ s - 1 := by
  unfold delta
  refine (natDegree_C_mul_le _ _).trans ((natDegree_sub_le _ _).trans (max_le ?_ (by simp)))
  simpa using natDegree_pow_le_of_le (s - 1) (affine_bound a L)

theorem delta_top (a L : ℂ) {s : ℕ} (hs : 2 ≤ s) :
    (delta a L s).coeff (s - 1) = -a / ((s - 1).factorial : ℂ) * a ^ (s - 1) := by
  rw [delta, coeff_C_mul, coeff_sub_eq_left_of_lt (by rw [natDegree_C]; omega)]
  congr 1
  simpa [coeff_C_mul_X, coeff_add, coeff_C] using
    coeff_pow_of_natDegree_le (m := s - 1) (affine_bound a L)

theorem row_bound (a L : ℂ) (w : ℕ → ℕ → ℂ) (m : ℕ) :
    (row a L w m).natDegree ≤ m - 1 := by
  apply natDegree_sum_le_of_forall_le
  intro j _
  exact (natDegree_C_mul_le _ _).trans ((delta_bound _ _ _).trans (by omega))

theorem row_top (a L : ℂ) (w : ℕ → ℕ → ℂ) {m : ℕ} (hm : 2 ≤ m) :
    (row a L w m).coeff (m - 1) =
      w m 0 * (-a / ((m - 1).factorial : ℂ) * a ^ (m - 1)) := by
  rw [row, finset_sum_coeff, Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr (by omega)),
    coeff_C_mul, Nat.sub_zero, delta_top _ _ hm]
  intro j _ hne
  exact coeff_eq_zero_of_natDegree_lt ((natDegree_C_mul_le _ _).trans_lt
    ((delta_bound _ _ _).trans_lt (by omega)))

theorem row_top_ne {a : ℂ} (ha : a ≠ 0) (L : ℂ) (w : ℕ → ℕ → ℂ) {m : ℕ}
    (hm : 2 ≤ m) (hw : w m 0 ≠ 0) : (row a L w m).coeff (m - 1) ≠ 0 := by
  rw [row_top _ _ _ hm]
  exact mul_ne_zero hw (mul_ne_zero
    (div_ne_zero (neg_ne_zero.mpr ha) (by exact_mod_cast Nat.factorial_ne_zero (m - 1)))
    (pow_ne_zero _ ha))

theorem natDegree_row {a : ℂ} (ha : a ≠ 0) (L : ℂ) (w : ℕ → ℕ → ℂ) {m : ℕ}
    (hm : 2 ≤ m) (hw : w m 0 ≠ 0) : (row a L w m).natDegree = m - 1 :=
  le_antisymm (row_bound _ _ _ _) (le_natDegree_of_ne_zero (row_top_ne ha L w hm hw))

variable {I : Type*} [Fintype I] (m : I → ℕ)
  (hinj : Function.Injective m) (hm : ∀ i, 2 ≤ m i)
  {a : ℂ} (ha : a ≠ 0) (L : ℂ) (w : ℕ → ℕ → ℂ) (hw : ∀ i, w (m i) 0 ≠ 0)

section Triangular

include hinj hm ha hw

theorem eliminate (p : I → ℂ) (h : (∑ i, C (p i) * row a L w (m i)) = 0) :
    ∀ i, p i = 0 := by
  classical
  intro i
  by_contra hi
  let s := Finset.univ.filter (fun i => p i ≠ 0)
  have sne : s.Nonempty := ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
  obtain ⟨j, hj, hmax⟩ := Finset.exists_max_image s m sne
  have hcoeff := congrArg (fun Q : ℂ[X] => Q.coeff (m j - 1)) h
  dsimp only at hcoeff
  rw [finset_sum_coeff, Finset.sum_eq_single_of_mem j (Finset.mem_univ _), coeff_C_mul,
    coeff_zero] at hcoeff
  · exact (mul_ne_zero (Finset.mem_filter.mp hj).2 (row_top_ne ha L w (hm j) (hw j))) hcoeff
  · intro k hk hne
    by_cases hn : p k = 0
    · simp [hn]
    have hlt := lt_of_le_of_ne (hmax k (Finset.mem_filter.mpr ⟨hk, hn⟩)) (hinj.ne hne)
    have hj2 := hm j
    exact coeff_eq_zero_of_natDegree_lt ((natDegree_C_mul_le _ _).trans_lt
      ((row_bound _ _ _ _).trans_lt (by omega)))

/-- Any distinct finite list of weights at least two can be separated. -/
theorem independent (p : I → ℂ)
    (h : ∀ n : ℤ, (∑ i, p i * triangular a L w (m i) n) = 0) : ∀ i, p i = 0 := by
  apply eliminate m hinj hm ha L w hw p
  apply Polynomial.eq_of_infinite_eval_eq
  refine (Set.infinite_range_of_injective (Int.cast_injective (α := ℂ))).mono ?_
  rintro _ ⟨n, rfl⟩
  simp only [Set.mem_setOf_eq, eval_finset_sum, eval_mul, eval_C, eval_row, eval_zero, h]

theorem linearIndependent : LinearIndependent ℂ (fun i => triangular a L w (m i)) := by
  rw [Fintype.linearIndependent_iff]
  intro p hp
  apply MonodromyDegree.independent m hinj hm ha L w hw p
  intro n
  simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] using congrFun hp n

end Triangular

section Germs
variable {R : Type*} [CommRing R] [Algebra ℂ R]

/-- A single translation determines the action for all windings. -/
theorem winding (U : R ≃ₐ[ℂ] R) (z : R) (c : ℂ)
    (hu : U z = z + algebraMap ℂ R c) (n : ℤ) :
    (U ^ n) z = z + algebraMap ℂ R (c * n) := by
  have step (j : ℤ) : (U ^ (j+1)) z = (U ^ j) z + algebraMap ℂ R c := by
    rw [zpow_add, AlgEquiv.mul_apply, zpow_one, hu, map_add, AlgEquiv.commutes]
  induction n using Int.induction_on with
  | zero => simp
  | succ i ih =>
    rw [step, ih]
    simp [mul_add, add_assoc]
  | pred i ih =>
    apply add_right_cancel (b := algebraMap ℂ R c)
    rw [← step, sub_add_cancel, ih]
    simp [mul_sub, add_assoc]

theorem fixed_winding (U : R ≃ₐ[ℂ] R) (z : R) (hu : U z = z) (n : ℤ) :
    (U ^ n) z = z := by
  simpa using winding U z 0 (by simpa using hu) n

/-- The loops act on germs in traversal order: U^(-n), V, U^n, V^(-1). -/
def commutator (U V : R ≃ₐ[ℂ] R) (n : ℤ) (z : R) : R :=
  V.symm ((U ^ n) (V ((U ^ (-n)) z)))

/-- Single-loop actions at 0 and 1 give the full increment, including
the inverse final loop, for all integer windings. -/
theorem commutator_formula (U V : R ≃ₐ[ℂ] R) (z F : R) (c b : ℂ)
    (r : ℕ) (hU : U z = z + algebraMap ℂ R c) (hV : V z = z)
    (hu : U F = F) (hv : V F = F + algebraMap ℂ R b * z ^ r) (n : ℤ) :
    commutator U V n F - F =
      algebraMap ℂ R b * ((z + algebraMap ℂ R (c * n)) ^ r - z ^ r) := by
  apply V.injective
  rw [commutator, map_sub, AlgEquiv.apply_symm_apply, fixed_winding U F hu,
    hv, map_add, fixed_winding U F hu, map_mul, AlgEquiv.commutes, map_pow,
    winding U z c hU, map_mul V, AlgEquiv.commutes, map_sub V, map_pow V, map_pow V,
    map_add V, hV, AlgEquiv.commutes]
  ring


/-- Either logarithm returns. The two loops may translate it by any
complex constants, including zero. -/
theorem log_returns (U V : R ≃ₐ[ℂ] R) (z : R) (c d : ℂ)
    (hU : U z = z + algebraMap ℂ R c) (hV : V z = z + algebraMap ℂ R d)
    (n : ℤ) : commutator U V n z = z := by
  apply V.injective
  rw [commutator, AlgEquiv.apply_symm_apply, winding U z c hU,
    map_add V, hV, AlgEquiv.commutes, map_add (U ^ n), map_add (U ^ n),
    winding U z c hU, AlgEquiv.commutes, AlgEquiv.commutes, Int.cast_neg,
    mul_neg, map_neg]
  ring

/-- Actions on the logarithm and the polylogarithms at one place.
Index zero is a harmless additional symbol, never used in a row. -/
structure Branch (R : Type*) [CommRing R] [Algebra ℂ R] where
  U : R ≃ₐ[ℂ] R
  V : R ≃ₐ[ℂ] R
  ev : R →ₐ[ℂ] ℂ
  z : R
  F : ℕ → R
  log_zero : U z = z + algebraMap ℂ R period
  log_one : V z = z
  li_zero : ∀ s, 1 ≤ s → U (F s) = F s
  li_one : ∀ s, 1 ≤ s → V (F s) =
    F s + algebraMap ℂ R (-period / ((s-1).factorial : ℂ)) * z ^ (s-1)

def response (b : Branch R) (weights : ℕ → ℕ → ℂ) (r : ℕ) (n : ℤ) : ℂ :=
  ∑ j ∈ Finset.range r, weights r j *
    b.ev (commutator b.U b.V n (b.F (r-j)) - b.F (r-j))

theorem eval_response (b : Branch R) (weights : ℕ → ℕ → ℂ) (r : ℕ) (n : ℤ) :
    response b weights r n = triangular period (b.ev b.z) weights r n := by
  apply Finset.sum_congr rfl
  intro j hj
  have hj' : 1 ≤ r-j := by have := Finset.mem_range.mp hj; omega
  rw [commutator_formula _ _ _ _ _ _ _ b.log_zero b.log_one
    (b.li_zero _ hj') (b.li_one _ hj')]
  simp [increment]

/-- A single variable winding changes only the selected place.
This hypothesis allows the corrected coefficients at each place to be
arbitrary scalars at the chosen germ. The analytic passage to the
individual loop automorphisms and to the continued relation is external. -/
theorem all_places {S : Type*} [Fintype S] [DecidableEq S]
    {J : S → Type*} [∀ s, Fintype (J s)]
    (degreeAt : ∀ s, J s → ℕ)
    (inj : ∀ s, Function.Injective (degreeAt s))
    (pos : ∀ s j, 2 ≤ degreeAt s j) (b : S → Branch R)
    (weights : S → ℕ → ℕ → ℂ)
    (diag : ∀ s j, weights s (degreeAt s j) 0 ≠ 0)
    (p value : ∀ s, J s → ℂ) (p₀ : ℂ)
    (base : p₀ + (∑ s, ∑ j, p s j * value s j) = 0)
    (continued : ∀ q : S, ∀ n : ℤ, p₀ +
      (∑ s, ∑ j, p s j * (value s j +
        (if s = q then response (b s) (weights s) (degreeAt s j) n else 0))) = 0) :
    p₀ = 0 ∧ ∀ s j, p s j = 0 := by
  have hp (q : S) : ∀ j, p q j = 0 := by
    apply MonodromyDegree.independent (degreeAt q) (inj q) (pos q) period_ne_zero
      ((b q).ev (b q).z) (weights q) (diag q) (p q)
    intro n
    have hh := continued q n
    simp only [mul_add, Finset.sum_add_distrib, ← add_assoc, base, zero_add] at hh
    rw [Finset.sum_eq_single q] at hh
    · simpa only [if_true, eval_response] using hh
    · intro s _ hne
      simp [hne]
    · simp
  exact ⟨by simpa [hp] using base, hp⟩

/-- Zagier's Bernoulli coefficients have precisely the selected projection
as diagonal. The nonzero scalar e.g. 1, 1/2 or 1/(2i) survives. -/
theorem zagier_degree (l u : ℂ) (d : ℕ → ℂ) {r : ℕ} (hr : 2 ≤ r) (hd : d r ≠ 0) :
    (row period l (zagierWeights u d) r).natDegree = r - 1 ∧
    (row period l (zagierWeights u d) r).leadingCoeff =
      d r * (-period / ((r-1).factorial : ℂ) * period ^ (r-1)) ∧
    (row period l (zagierWeights u d) r).leadingCoeff ≠ 0 := by
  have hh : zagierWeights u d r 0 ≠ 0 := by simpa [zagierWeights] using hd
  have hdeg := natDegree_row period_ne_zero l _ hr hh
  refine ⟨hdeg, ?_, ?_⟩
  · rw [leadingCoeff, hdeg, row_top _ _ _ hr]
    simp [zagierWeights]
  · rw [leadingCoeff, hdeg]
    exact row_top_ne period_ne_zero l _ hr hh

end Germs
end MonodromyDegree

#print axioms MonodromyDegree.commutator_formula
#print axioms MonodromyDegree.natDegree_row
#print axioms MonodromyDegree.independent
#print axioms MonodromyDegree.eval_response
#print axioms MonodromyDegree.all_places

#print axioms MonodromyDegree.log_returns
#print axioms MonodromyDegree.zagier_degree
#print axioms MonodromyDegree.row_top_ne
#print axioms MonodromyDegree.grid_zero

