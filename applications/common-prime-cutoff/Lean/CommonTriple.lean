import CommonPadding

/-! The padded triples satisfy the hypotheses on integer coefficients
in Proposition 3.1. The union of supports is fixed even when the
assignment of primes to coefficients changes. -/
open ArithmeticLocalization
open scoped Classical
noncomputable section
namespace CommonPrimeCutoff.Padding
set_option maxHeartbeats 1300000
variable {ι : Type} {X B n : ℕ}

variable {p : ι → ℕ} {t : Finset ι} {r : Fin 3 ↪ ι} {d : ι}

def enlarged (t : Finset ι) (r : Fin 3 ↪ ι) := t ∪ Finset.univ.image r

theorem enlarged_card (ht : t.card ≤ n) (r : Fin 3 ↪ ι) : (enlarged t r).card ≤ n+3 := by
  apply (Finset.card_union_le ..).trans
  exact Nat.add_le_add ht (Finset.card_image_le.trans (by simp))

def triple (p : ι → ℕ) (t : Finset ι) (r : Fin 3 ↪ ι) (s : ι → Fin 3)
    (u : ι → ℕ) (v : Fin 3 → ℕ) (j : Fin 3) : ℕ :=
  base p t s u j * p (r j) ^ v j

structure Admissible (p : ι → ℕ) (P : Finset ι) (X B n : ℕ) (a : Fin 3 → ℕ) : Prop where
  pos : ∀ j, 0 < a j
  support : ∀ j q, Nat.Prime q → q ∣ a j → ∃ i ∈ P, p i = q
  coprime : ∀ j k, j ≠ k → (a j).Coprime (a k)
  even : ∃ j, 2 ∣ a j
  bound : ∀ j, scale X n ≤ a j ∧ a j ≤ B^(n+1) * scale X n

theorem divides (hp : ∀ i, (p i).Prime) (s : ι → Fin 3) (u : ι → ℕ)
    (v : Fin 3 → ℕ) (j : Fin 3) (q : ℕ) (hq : q.Prime) (h : q ∣ triple p t r s u v j) :
    ∃ i ∈ enlarged t r, p i = q := by
  rcases hq.dvd_mul.mp h with h|h
  · obtain ⟨i,hi,e⟩ := (hq.prime.dvd_finset_prod_iff _).mp h
    exact ⟨i,Finset.mem_union_left _ (Finset.mem_filter.mp hi).1,
      ((Nat.dvd_prime (hp i)).mp (hq.dvd_of_dvd_pow e) |>.resolve_left hq.ne_one).symm⟩
  · exact ⟨r j,Finset.mem_union_right _ (Finset.mem_image.mpr ⟨j,Finset.mem_univ j,rfl⟩),
      ((Nat.dvd_prime (hp _)).mp (hq.dvd_of_dvd_pow h) |>.resolve_left hq.ne_one).symm⟩

theorem coprime (hp : ∀ i, (p i).Prime) (hinj : Function.Injective p)
    (hr : ∀ j, r j ∉ t) (s : ι → Fin 3) (u : ι → ℕ) (v : Fin 3 → ℕ)
    (j k : Fin 3) (hjk : j ≠ k) :
    (triple p t r s u v j).Coprime (triple p t r s u v k) := by
  have h (a b : ι) (ha : a ≠ b) (l m : ℕ) : (p a ^ l).Coprime (p b ^ m) :=
    Nat.Coprime.pow _ _ ((Nat.coprime_primes (hp a) (hp b)).mpr (hinj.ne ha))
  unfold triple base
  rw [Nat.coprime_mul_iff_left,Nat.coprime_mul_iff_right,Nat.coprime_mul_iff_right]
  refine ⟨⟨?_,?_⟩,?_,h _ _ (r.injective.ne hjk) _ _⟩
  · apply Nat.coprime_prod_left_iff.mpr
    intro a ha
    apply Nat.coprime_prod_right_iff.mpr
    intro b hb
    exact h _ _ (fun e => hjk ((Finset.mem_filter.mp ha).2.symm.trans
      ((congrArg s e).trans (Finset.mem_filter.mp hb).2))) _ _
  · exact Nat.coprime_prod_left_iff.mpr fun a ha =>
      h a (r k) (fun e => hr k (e ▸ (Finset.mem_filter.mp ha).1)) _ _
  · exact Nat.coprime_prod_right_iff.mpr fun b hb =>
      h (r j) b (fun e => hr j (e.symm ▸ (Finset.mem_filter.mp hb).1)) _ _

theorem even (hd : p d = 2) (hd' : d ∈ t ∨ ∃ j, r j = d)
    (s : ι → Fin 3) (u : ι → ℕ) (v : Fin 3 → ℕ) (hu : ∀ i, 0 < u i) (hv : ∀ j, 0 < v j) :
    ∃ j, 2 ∣ triple p t r s u v j := by
  rcases hd' with ht|⟨j,hj⟩
  · refine ⟨s d,dvd_mul_of_dvd_left ?_ _⟩
    have e : 2 ∣ p d ^ u d := hd ▸ dvd_pow_self _ (hu d).ne'
    exact e.trans (Finset.dvd_prod_of_mem _ (Finset.mem_filter.mpr ⟨ht,rfl⟩))
  · refine ⟨j,dvd_mul_of_dvd_right ?_ _⟩
    rw [hj,hd]
    exact dvd_pow_self _ (hv j).ne'

theorem admissible (hp : ∀ i, (p i).Prime) (hinj : Function.Injective p)
    (hr : ∀ j, r j ∉ t) (hd : p d = 2) (hd' : d ∈ t ∨ ∃ j, r j = d)
    (s : ι → Fin 3) (u : ι → ℕ) (v : Fin 3 → ℕ) (hu : ∀ i, 0 < u i) (hv : ∀ j, 0 < v j)
    (hb : ∀ j, scale X n ≤ triple p t r s u v j ∧
      triple p t r s u v j ≤ B^(n+1) * scale X n) :
    Admissible p (enlarged t r) X B n (triple p t r s u v) where
  pos j := mul_pos (base_pos hp t s u j) (pow_pos (hp _).pos _)
  support := divides hp s u v
  coprime := coprime hp hinj hr s u v
  even := even hd hd' s u v hu hv
  bound := hb

end CommonPrimeCutoff.Padding
#print axioms CommonPrimeCutoff.Padding.enlarged_card
#print axioms CommonPrimeCutoff.Padding.admissible
