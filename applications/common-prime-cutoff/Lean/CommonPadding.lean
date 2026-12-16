import CommonPaired

/-! The balancing step of §3 over ℚ, with the exponents and size
bounds of the draft. The three auxiliary primes are chosen before the
exponents. -/
open ArithmeticLocalization
open scoped Classical
noncomputable section
namespace CommonPrimeCutoff.Padding
set_option maxHeartbeats 1300000
variable {ι : Type} {X B n : ℕ}


def scale (X n : ℕ) := X ^ (n * (n+1) + 1)

/-- Choose three indices outside the prescribed set, including the
index d of 2 if needed. -/
theorem reserve (t R : Finset ι) (d : ι) (hd : d ∈ R)
    (ht : t.card ≤ n) (hr : n + 3 ≤ R.card) :
    ∃ r : Fin 3 ↪ ι, (∀ j, r j ∈ R ∧ r j ∉ t) ∧ (d ∈ t ∨ ∃ j, r j = d) := by
  have h₃ : 3 ≤ (R \ t).card := by
    have h := Finset.card_sdiff_add_card_inter R t
    have h' := Finset.card_le_card (Finset.inter_subset_right (s₁ := R) (s₂ := t))
    omega
  have hs : {d} \ t ⊆ R \ t := Finset.sdiff_subset_sdiff (Finset.singleton_subset_iff.mpr hd)
    (Finset.Subset.refl _)
  have hc : ({d} \ t : Finset ι).card ≤ 3 :=
    (Finset.card_le_card Finset.sdiff_subset).trans (by simp)
  obtain ⟨U,hu,hU,he⟩ := Finset.exists_subsuperset_card_eq hs hc h₃
  let e := (Finset.equivFinOfCardEq he).symm
  let r : Fin 3 ↪ ι := ⟨fun j => (e j).val,fun _ _ h => e.injective (Subtype.ext h)⟩
  refine ⟨r,fun j => Finset.mem_sdiff.mp (hU (e j).property),?_⟩
  by_cases h : d ∈ t
  · exact .inl h
  let a : U := ⟨d,hu (by simp [h])⟩
  exact .inr ⟨e.symm a,congrArg Subtype.val (e.apply_symm_apply a)⟩

/-- Add any one of n+1 consecutive powers of the balancing prime. -/
theorem balance {a b Y : ℕ} (ha : 0 < a) (haY : a < Y) (hb : 1 < b) (hbB : b ≤ B) (n : ℕ) :
    ∃ k : ℕ, 0 < k ∧ ∀ l : ℕ, k ≤ l → l ≤ k + n →
      Y ≤ a * b ^ l ∧ a * b ^ l ≤ B ^ (n+1) * Y := by
  have he : ∃ k : ℕ, Y ≤ a * b ^ k := by
    refine ⟨Y,(Nat.lt_two_pow_self : Y < 2^Y).le.trans ?_⟩
    exact (Nat.pow_le_pow_left hb _).trans (Nat.le_mul_of_pos_left _ ha)
  let k := Nat.find he
  have hk : Y ≤ a * b ^ k := Nat.find_spec he
  have hk₀ : 0 < k := by
    by_contra! h
    rw [show k = 0 by omega,pow_zero,mul_one] at hk
    omega
  refine ⟨k,hk₀,fun l hl hl' => ⟨hk.trans (Nat.mul_le_mul_left _
    (Nat.pow_le_pow_right (by omega) hl)),?_⟩⟩
  have hlow : a * b ^ (k-1) ≤ Y :=
    (lt_of_not_ge (Nat.find_min he (show k-1 < k by omega))).le
  calc
    a * b ^ l ≤ a * b ^ ((k-1)+(n+1)) := Nat.mul_le_mul_left _
      (Nat.pow_le_pow_right (by omega) (by omega))
    _ = b ^ (n+1) * (a * b ^ (k-1)) := by rw [pow_add]; ring
    _ ≤ _ := Nat.mul_le_mul (Nat.pow_le_pow_left hbB _) hlow

def base (p : ι → ℕ) (t : Finset ι) (s : ι → Fin 3) (u : ι → ℕ) (j : Fin 3) :=
  ∏ i ∈ t.filter (fun i => s i = j), p i ^ u i

theorem base_pos {p : ι → ℕ} (hp : ∀ i, (p i).Prime) (t : Finset ι) (s : ι → Fin 3)
    (u : ι → ℕ) (j : Fin 3) : 0 < base p t s u j :=
  Finset.prod_pos fun i _ => pow_pos (hp i).pos _

theorem base_lt {p : ι → ℕ} (hX : 1 < X) (hpX : ∀ i, p i ≤ X)
    (t : Finset ι) (ht : t.card ≤ n) (s : ι → Fin 3) (u : ι → ℕ) (hu : ∀ i, u i ≤ n+1)
    (j : Fin 3) : base p t s u j < scale X n := by
  let V := t.filter (fun i => s i = j)
  calc
    base p t s u j ≤ ∏ _i ∈ V, X ^ (n+1) := Finset.prod_le_prod (by intros; omega)
      fun i _ => (Nat.pow_le_pow_left (hpX i) _).trans
        (Nat.pow_le_pow_right (by omega) (hu i))
    _ = X ^ (V.card * (n+1)) := by rw [Finset.prod_const,← pow_mul,mul_comm]
    _ < scale X n := by
      apply (Nat.pow_lt_pow_iff_right hX).mpr
      exact Nat.lt_succ_of_le (Nat.mul_le_mul_right _
        ((Finset.card_filter_le ..).trans ht))

end CommonPrimeCutoff.Padding
#print axioms CommonPrimeCutoff.Padding.reserve
#print axioms CommonPrimeCutoff.Padding.balance
#print axioms CommonPrimeCutoff.Padding.base_lt
