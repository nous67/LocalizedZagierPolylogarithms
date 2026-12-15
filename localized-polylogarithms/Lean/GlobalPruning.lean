import GlobalSieve

/-!
# Stability of the number-field laws under arbitrary deletions

The same deletion can be used for all residue and rectangle tests.
Conditioning costs at most the discarded mass on every event, and at
most twice that mass on bounded complex tests. The number of discarded
points and the number of admissible moduli do not enter the bounds.
-/
noncomputable section
open scoped Classical
open NumberField Filter Real Finset GlobalSieve
namespace GlobalPruning

section Finite
variable {Y : Type*} {S T : Finset Y} {w : Y → ℝ}

private theorem increase (hT : T ⊆ S) (hw : ∀ x ∈ S, 0 ≤ w x)
    (hS : ∑ x ∈ S, w x = 1) (ht : 0 < ∑ x ∈ T, w x)
    (P : Y → Prop) [DecidablePred P] :
    (∑ x ∈ T with P x, w x) / (∑ x ∈ T, w x) - (∑ x ∈ S with P x, w x)
      ≤ 1 - ∑ x ∈ T, w x := by
  have h₁ := sum_le_sum_of_subset_of_nonneg (f := w)
    (filter_subset_filter P hT) (fun x hx _ => hw x (mem_filter.mp hx).1)
  have h₂ : (∑ x ∈ T, w x) ≤ 1 :=
    (sum_le_sum_of_subset_of_nonneg hT (fun x hx _ => hw x hx)).trans_eq hS
  have h₃ : (∑ x ∈ T with P x, w x) / (∑ x ∈ T, w x) ≤ 1 :=
    (div_le_one ht).mpr (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      (fun x hx _ => hw x (hT hx)))
  have h₄ := mul_le_of_le_one_right (sub_nonneg.mpr h₂) h₃
  rw [sub_mul, one_mul, mul_div_cancel₀ _ ht.ne'] at h₄
  linarith only [h₁,h₄]

/-- The total variation distance to a conditional probability is at most
the deleted mass. Taking the deleted set itself realizes equality. -/
theorem event (hT : T ⊆ S) (hw : ∀ x ∈ S, 0 ≤ w x)
    (hS : ∑ x ∈ S, w x = 1) (ht : 0 < ∑ x ∈ T, w x)
    (P : Y → Prop) [DecidablePred P] :
    |(∑ x ∈ T with P x, w x) / (∑ x ∈ T, w x) - (∑ x ∈ S with P x, w x)|
      ≤ 1 - ∑ x ∈ T, w x := by
  rw [abs_le]
  refine ⟨?_, increase hT hw hS ht P⟩
  have h := increase hT hw hS ht (fun x => ¬ P x)
  have ha := sum_filter_add_sum_filter_not T P w
  have hb := sum_filter_add_sum_filter_not S P w
  rw [hS] at hb
  have he := congrArg (fun t => t / (∑ x ∈ T, w x)) ha
  dsimp only at he
  rw [add_div, div_self ht.ne'] at he
  linarith only [he,hb,h]

/-- A bounded complex test includes a character restricted to a rectangle. -/
theorem complex_test (hT : T ⊆ S) (hw : ∀ x ∈ S, 0 ≤ w x)
    (hS : ∑ x ∈ S, w x = 1) (ht : 0 < ∑ x ∈ T, w x)
    (f : Y → ℂ) (hf : ∀ x ∈ S, ‖f x‖ ≤ 1) :
    ‖(∑ x ∈ T, (w x / (∑ y ∈ T, w y)) • f x) - ∑ x ∈ S, w x • f x‖ ≤
      2 * (1 - ∑ x ∈ T, w x) := by
  let m := ∑ x ∈ T, w x
  have hm : m ≤ 1 :=
    (sum_le_sum_of_subset_of_nonneg hT (fun x hx _ => hw x hx)).trans_eq hS
  have h₁ : ‖(∑ x ∈ T, (w x / m) • f x) - ∑ x ∈ T, w x • f x‖ ≤ 1 - m := by
    rw [← sum_sub_distrib]
    have hb (x : Y) (hx : x ∈ T) : ‖(w x / m) • f x - w x • f x‖ ≤ w x / m - w x := by
      have hp : 0 ≤ w x / m - w x := sub_nonneg.mpr
        (le_div_self (hw x (hT hx)) ht hm)
      rw [← sub_smul, norm_smul, Real.norm_eq_abs, abs_of_nonneg hp]
      exact mul_le_of_le_one_right hp (hf x (hT hx))
    refine (norm_sum_le_of_le T hb).trans ?_
    rw [sum_sub_distrib, ← sum_div, div_self ht.ne']
  have h₂ : ‖(∑ x ∈ T, w x • f x) - ∑ x ∈ S, w x • f x‖ ≤ 1 - m := by
    rw [norm_sub_rev, ← sum_sdiff_eq_sub hT]
    have hb (x : Y) (hx : x ∈ S \ T) : ‖w x • f x‖ ≤ w x := by
      have hs := (mem_sdiff.mp hx).1
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hw x hs)]
      exact mul_le_of_le_one_right (hw x hs) (hf x hs)
    exact (norm_sum_le_of_le _ hb).trans_eq (by rw [sum_sdiff_eq_sub hT, hS])
  rw [two_mul]
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add h₁ h₂)

end Finite

variable {F : Type} [Field F] [NumberField F] {J C : Type*} [Fintype J]
    {b : Module.Basis J ℤ (𝓞 F)} {P : Family J C}
    {H W cap X ε η : ℝ} {S : C → Finset (𝓞 F)} {w : C → 𝓞 F → ℝ}

/-- The chosen weights are zero off the retained support. -/
def condition (T : C → Finset (𝓞 F)) (w : C → 𝓞 F → ℝ) (i : C) (x : 𝓞 F) :=
  if x ∈ T i then w i x / (∑ y ∈ T i, w i y) else 0

omit [NumberField F] in
theorem mass (T : C → Finset (𝓞 F)) (w : C → 𝓞 F → ℝ) (i : C)
    (Q : 𝓞 F → Prop) [DecidablePred Q] :
    (∑ x ∈ T i with Q x, condition T w i x) =
      (∑ x ∈ T i with Q x, w i x) / (∑ x ∈ T i, w i x) := by
  rw [sum_div]
  exact sum_congr rfl fun x hx => if_pos (mem_filter.mp hx).1

theorem trim (G : Discrete b P H W cap X ε S w)
    (T : C → Finset (𝓞 F)) (hT : ∀ i, T i ⊆ S i)
    (loss : ∀ i, 1 - ∑ x ∈ T i, w i x ≤ η) (hη : η ≤ 1/2) :
    Discrete b P H W (2*cap) X (ε+η) T (condition T w) := by
  have hm (i : C) : 1/2 ≤ ∑ x ∈ T i, w i x := by linarith only [loss i,hη]
  have ht (i : C) : 0 < ∑ x ∈ T i, w i x := lt_of_lt_of_le (by norm_num) (hm i)
  refine ⟨fun i x hx => G.valid i x (hT i hx),
    fun i j h x hx y hy => G.separate i j h x (hT i hx) y (hT j hy), ?_, ?_, ?_⟩
  · intro i x hx
    obtain ⟨hpos,hcap⟩ := G.atom i x (hT i hx)
    rw [condition, if_pos hx]
    refine ⟨div_pos hpos (ht i), (div_le_iff₀ (ht i)).mpr (hcap.trans ?_)⟩
    calc
      cap = 2 * cap * (1/2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hm i) (mul_nonneg (by norm_num) (hpos.le.trans hcap))
  · intro i
    have he := mass T w i (fun _ => True)
    simpa only [filter_true, div_self (ht i).ne'] using he
  · intro i q hq hn v hv A hA l r hbox
    rw [mass, add_comm ε]
    have h := event (hT i) (fun x hx => (G.atom i x hx).1.le) (G.total i) (ht i)
      (fun x => Ideal.Quotient.mk q x = v ∧ AmbientTile.scaled b H x ∈ A)
    exact (abs_sub_le _ _ _).trans (add_le_add (h.trans (loss i))
      (G.bound i q hq hn v hv A hA l r hbox))

theorem delete (G : Discrete b P H W cap X ε S w)
    (T : C → Finset (𝓞 F)) (hT : ∀ i, T i ⊆ S i)
    (loss : ∀ i, ∑ x ∈ S i \ T i, w i x ≤ η) (hη : η ≤ 1/2) :
    Discrete b P H W (2*cap) X (ε+η) T (condition T w) := by
  apply trim G T hT _ hη
  intro i
  simpa only [sum_sdiff_eq_sub (hT i), G.total i] using loss i

/-- Negligible loss preserves all fixed precision and modulus exponents.
Both support families and the surviving weights are independent of A,B. -/
theorem stable (h wt c : ℕ → ℝ) (S T : ℕ → C → Finset (𝓞 F)) (w : ℕ → C → 𝓞 F → ℝ)
    (G : ∀ A B : ℝ, 0 ≤ A → 0 ≤ B → ∀ᶠ t : ℕ in atTop,
      Discrete b P (h t) (wt t) (c t) (exp (B*t)) (exp (-A*t)) (S t) (w t))
    (ht : ∀ᶠ t : ℕ in atTop, ∀ i, T t i ⊆ S t i)
    (loss : ∀ A : ℝ, 0 ≤ A → ∀ᶠ t : ℕ in atTop,
      ∀ i, 1 - ∑ x ∈ T t i, w t i x ≤ exp (-A*t)) :
    ∀ A B : ℝ, 0 ≤ A → 0 ≤ B → ∀ᶠ t : ℕ in atTop,
      Discrete b P (h t) (wt t) (2*c t) (exp (B*t)) (exp (-A*t))
        (T t) (condition (T t) (w t)) := by
  intro A B hA hB
  filter_upwards [G (A+1) B (by positivity) hB, ht, loss (A+1) (by positivity),
    eventually_ge_atTop (1:ℕ)] with t hg hT hl h1
  have h2 : 2 ≤ exp (t:ℝ) :=
    (show (2:ℝ) ≤ (t:ℝ)+1 by linarith [show (1:ℝ) ≤ t by exact_mod_cast h1]).trans
      (add_one_le_exp _)
  have he : exp (-(A+1)*t) + exp (-(A+1)*t) ≤ exp (-A*t) := by
    rw [← two_mul]
    refine (mul_le_mul_of_nonneg_right h2 (exp_pos _).le).trans_eq ?_
    rw [← Real.exp_add]
    congr 1
    ring
  have hu : exp (-(A+1)*t) ≤ 1/2 := by
    have hv : exp (-A*t) ≤ 1 :=
      exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity))
    linarith only [he,hv]
  have hcut := trim hg (T t) hT hl hu
  exact ⟨hcut.valid, hcut.separate, hcut.atom, hcut.total,
    fun i q hq hn v hv D hD l r hd => (hcut.bound i q hq hn v hv D hD l r hd).trans he⟩

open TileScales

/-- Existence and stability of the same number-field laws. The deletion
may depend on every label of the original system. -/
theorem laws (b : Module.Basis J ℤ (𝓞 F)) (P : Family J C) [Fintype C] [Nonempty C] :
    ∃ (S : ℕ → C → Finset (𝓞 F)) (w : ℕ → C → 𝓞 F → ℝ),
      (∀ A B : ℝ, 0 ≤ A → 0 ≤ B → ∀ᶠ t : ℕ in atTop,
        Discrete b P (height t) (exp ((t:ℝ)^2)) (atomCap F C t)
          (exp (B*t)) (exp (-A*t)) (S t) (w t)) ∧
      ∀ T : ℕ → C → Finset (𝓞 F), (∀ᶠ t : ℕ in atTop, ∀ i, T t i ⊆ S t i) →
        (∀ A : ℝ, 0 ≤ A → ∀ᶠ t : ℕ in atTop, ∀ i, 1 - ∑ x ∈ T t i, w t i x ≤ exp (-A*t)) →
      ∀ A B : ℝ, 0 ≤ A → 0 ≤ B → ∀ᶠ t : ℕ in atTop,
        Discrete b P (height t) (exp ((t:ℝ)^2)) (2*atomCap F C t)
          (exp (B*t)) (exp (-A*t)) (T t) (condition (T t) (w t)) := by
  obtain ⟨S,w,h⟩ := GlobalSieve.laws b P
  exact ⟨S,w,h, fun T => stable height (fun t => exp ((t:ℝ)^2)) (atomCap F C) S T w h⟩

end GlobalPruning
#print axioms GlobalPruning.event
#print axioms GlobalPruning.complex_test
#print axioms GlobalPruning.trim
#print axioms GlobalPruning.delete
#print axioms GlobalPruning.stable
#print axioms GlobalPruning.laws
