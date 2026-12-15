import Mathlib

/-!
# A common rational slope for many approximate lattice relations

Section 8 uses candidate pairs (w, λ) in the number field. The finite
determinant argument works over any field. The approximation lemma allows
a separate normed ring, since the archimedean multiplier need not be rational.
-/

namespace CommonSlope

variable {K : Type*} [Field K]

def det (p q : K × K) : K := p.1 * q.2 - p.2 * q.1

/-- Two independent test pairs determine any third pair from its two
determinants, with no assumption on the individual coordinates. -/
theorem det_injective {p q : K × K} (hne : det p q ≠ 0) :
    Function.Injective (fun r : K × K => (det p r, det q r)) := by
  have fst (r : K × K) : det p q * r.1 = q.1 * det p r - p.1 * det q r := by
    unfold det
    ring
  have snd (r : K × K) : det p q * r.2 = q.2 * det p r - p.2 * det q r := by
    unfold det
    ring
  intro r s he
  have h₁ : det p r = det p s := congrArg Prod.fst he
  have h₂ : det q r = det q s := congrArg Prod.snd he
  apply Prod.ext
  · apply mul_left_cancel₀ hne
    rw [fst, fst, h₁, h₂]
  · apply mul_left_cancel₀ hne
    rw [snd, snd, h₁, h₂]

/-- The number of candidate pairs exceeds the number of possible
ordered pairs of determinants. Every two candidates are collinear. -/
theorem collinear {P : Finset (K × K)} {D : Finset K}
    (hcard : D.card ^ 2 < P.card)
    (hd : ∀ p ∈ P, ∀ q ∈ P, det p q ∈ D) :
    ∀ p ∈ P, ∀ q ∈ P, det p q = 0 := by
  intro p hp q hq
  by_contra hne
  let f : P → D × D := fun r =>
    (⟨det p r.val, hd p hp r.val r.property⟩, ⟨det q r.val, hd q hq r.val r.property⟩)
  have hi : Function.Injective f := by
    intro r s he
    apply Subtype.ext
    apply det_injective hne
    exact congrArg (fun z : D × D => (z.1.val, z.2.val)) he
  apply (not_le_of_gt hcard)
  simpa only [Fintype.card_prod, Fintype.card_coe, pow_two] using
    Fintype.card_le_of_injective f hi

/-- The common ratio λ/w determines a unique θ after division by A. -/
theorem unique_slope {P : Finset (K × K)} {D : Finset K} {A : K}
    (hA : A ≠ 0) (hcard : D.card ^ 2 < P.card)
    (hd : ∀ p ∈ P, ∀ q ∈ P, det p q ∈ D)
    (hw : ∀ p ∈ P, p.1 ≠ 0) :
    ∃! θ : K, ∀ p ∈ P, p.2 / p.1 = A * θ := by
  obtain ⟨p,hp⟩ := Finset.card_pos.mp (Nat.zero_le _ |>.trans_lt hcard)
  refine ⟨(p.2 / p.1) / A, ?_, ?_⟩
  · intro q hq
    rw [mul_div_cancel₀ _ hA, div_eq_div_iff (hw q hq) (hw p hp)]
    have h := collinear hcard hd p hp q hq
    unfold det at h
    exact (mul_comm _ _).trans (sub_eq_zero.mp h)
  · intro θ hθ
    rw [hθ p hp, mul_div_cancel_left₀ _ hA]

/-- Cardinal separation at the scale T = H^(d/10). The determinant
set has size at most M*T and the candidate set has size at least T^9/B.
The hypothesis B*M^2 < T^7 accounts for the loss factors. -/
theorem count_gap {m n : ℕ} {T M B : ℝ} (ht : 0 < T) (hb : 0 < B)
    (lower : T ^ 9 ≤ B * (n : ℝ)) (upper : (m : ℝ) ≤ M * T)
    (small : B * M ^ 2 < T ^ 7) : m ^ 2 < n := by
  have hard : B * (m : ℝ) ^ 2 < B * (n : ℝ) := by
    calc
      _ ≤ B * (M * T) ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) upper _) hb.le
      _ = B * M ^ 2 * T ^ 2 := by ring
      _ < T ^ 7 * T ^ 2 := mul_lt_mul_of_pos_right small (by positivity)
      _ = T ^ 9 := by ring
      _ ≤ _ := lower
  exact_mod_cast (mul_lt_mul_iff_right₀ hb).mp hard

variable {E : Type*} [NormedField E]

/-- Both points approximate multiplication by the same scalar in the
target field. Their determinant is small regardless of the size of the
scalar itself. -/
theorem determinant_bound (ρ : K →+* E) (a : E) {p q : K × K} {V ε : ℝ}
    (hp : ‖ρ p.1‖ ≤ V) (hq : ‖ρ q.1‖ ≤ V)
    (hep : ‖ρ p.2 - a * ρ p.1‖ ≤ ε) (heq : ‖ρ q.2 - a * ρ q.1‖ ≤ ε) :
    ‖ρ (det p q)‖ ≤ 2 * V * ε := by
  have hv := (norm_nonneg _).trans hp
  have eq : ρ (det p q) =
      ρ p.1 * (ρ q.2 - a * ρ q.1) - ρ q.1 * (ρ p.2 - a * ρ p.1) := by
    rw [det, map_sub, map_mul, map_mul]
    ring
  rw [eq]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul, norm_mul]
  exact (add_le_add (mul_le_mul hp heq (norm_nonneg _) hv)
    (mul_le_mul hq hep (norm_nonneg _) hv)).trans_eq (by ring)

/-- Application to all embeddings at once, taking E = ℂ if desired.
Λ is the dual lattice, D a finite set containing its small elements.
The first coordinates act on Λ. The result includes the conductor
membership and the rescaled displacement estimate before packing. -/
theorem common_center {ι : Type*} (ρ : ι → K →+* E) (α : ι → E)
    (Λ : AddSubgroup K) {P : Finset (K × K)} {D : Finset K} {A : K}
    {V ε : ℝ} (hA : A ≠ 0) (hcard : D.card ^ 2 < P.card)
    (bounded : ∀ z ∈ Λ, (∀ i, ‖ρ i z‖ ≤ 2 * V * ε) → z ∈ D)
    (act : ∀ p ∈ P, ∀ z ∈ Λ, p.1 * z ∈ Λ)
    (lattice : ∀ p ∈ P, p.2 ∈ Λ)
    (hw : ∀ p ∈ P, p.1 ≠ 0)
    (size : ∀ p ∈ P, ∀ i, ‖ρ i p.1‖ ≤ V)
    (approx : ∀ p ∈ P, ∀ i, ‖ρ i p.2 - ρ i A * α i * ρ i p.1‖ ≤ ε) :
    ∃! θ : K, ∀ p ∈ P, p.2 / p.1 = A * θ ∧ p.1 * (A * θ) ∈ Λ ∧
      ∀ i, ‖ρ i A‖ * ‖α i - ρ i θ‖ * ‖ρ i p.1‖ ≤ ε := by
  have hd : ∀ p ∈ P, ∀ q ∈ P, det p q ∈ D := by
    intro p hp q hq
    apply bounded
    · rw [det, mul_comm p.2 q.1]
      exact Λ.sub_mem (act p hp _ (lattice q hq)) (act q hq _ (lattice p hp))
    · intro i
      exact determinant_bound (ρ i) (ρ i A * α i) (size p hp i) (size q hq i)
        (approx p hp i) (approx q hq i)
  obtain ⟨θ, heq, huniq⟩ := unique_slope hA hcard hd hw
  refine ⟨θ, ?_, fun θ' hθ' => huniq θ' (fun p hp => (hθ' p hp).1)⟩
  intro p hp
  have hm : p.2 = A * θ * p.1 := (div_eq_iff (hw p hp)).mp (heq p hp)
  refine ⟨heq p hp, ?_, ?_⟩
  · rw [mul_comm, ← hm]
    exact lattice p hp
  · intro i
    rw [← norm_mul, ← norm_mul]
    have id : ρ i A * (α i - ρ i θ) * ρ i p.1 =
        -(ρ i p.2 - ρ i A * α i * ρ i p.1) := by
      rw [hm, map_mul, map_mul]
      ring
    rw [id, norm_neg]
    exact approx p hp i

end CommonSlope

#print axioms CommonSlope.det_injective
#print axioms CommonSlope.collinear
#print axioms CommonSlope.unique_slope
#print axioms CommonSlope.count_gap
#print axioms CommonSlope.determinant_bound
#print axioms CommonSlope.common_center
