import Mathlib

/-!
# A finite sieve with arbitrary depth

Suppose the positive intersections of the bad events, through order t,
are approximated by a product model, with an error growing geometrically
in the order. This file controls the complement of their union. The
induction compares the two models directly, and consequently the tail
cost contains only one elementary symmetric function of the model.
-/

noncomputable section
open Finset Filter
namespace TileSieve

variable {ι Ω : Type*}

/-- The elementary symmetric function of degree t over a finite set. -/
def elem (S : Finset ι) (t : ℕ) (q : ι → ℝ) : ℝ :=
  ∑ D ∈ S.powersetCard t, ∏ i ∈ D, q i

theorem elem_nonneg {S : Finset ι} {q : ι → ℝ}
    (hq : ∀ i ∈ S, 0 ≤ q i) (t : ℕ) : 0 ≤ elem S t q := by
  apply sum_nonneg
  intro D hD
  exact prod_nonneg fun i hi => hq _ ((mem_powersetCard.mp hD).1 hi)

@[simp] theorem elem_zero (S : Finset ι) (q : ι → ℝ) : elem S 0 q = 1 := by
  simp [elem]

theorem elem_insert [DecidableEq ι] {S : Finset ι} {i : ι}
    (hi : i ∉ S) (t : ℕ) (q : ι → ℝ) :
    elem (insert i S) (t+1) q = elem S (t+1) q + q i * elem S t q := by
  simp only [elem, powersetCard_eq_filter, sum_filter]
  rw [sum_powerset_insert hi, mul_sum]
  congr 1
  apply sum_congr rfl
  intro D hD
  have hn : i ∉ D := fun h => hi ((mem_powerset.mp hD) h)
  simp [card_insert_of_notMem hn, prod_insert hn]

private theorem arithmetic {n t : ℕ} {A W : ℝ} (hA : 0 ≤ A) (hW : 0 ≤ W) :
    A * (1 + (n:ℝ) * W) ^ (t+1) + A * W * (1 + (n:ℝ) * W) ^ t ≤
      A * (1 + ((n:ℝ)+1) * W) ^ (t+1) := by
  let u : ℝ := 1 + (n:ℝ) * W
  have hu : 0 ≤ u := by unfold u; positivity
  have hw : u ≤ u + W := le_add_of_nonneg_right hW
  calc
    _ = A * (u+W) * u^t := by unfold u; rw [pow_succ]; ring
    _ ≤ A * (u+W) * (u+W)^t :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hu hw t) (by positivity)
    _ = _ := by rw [show 1 + ((n:ℝ)+1) * W = u+W from by unfold u; ring, pow_succ]; ring

private theorem bounded_prod {S : Finset ι} {q : ι → ℝ}
    (hq : ∀ i ∈ S, q i ∈ Set.Icc (0:ℝ) 1) :
    (∏ i ∈ S, (1-q i)) ∈ Set.Icc (0:ℝ) 1 := by
  have h : ∀ i ∈ S, 0 ≤ 1-q i := fun i hi => sub_nonneg.mpr (hq i hi).2
  exact ⟨prod_nonneg h, prod_le_one h fun i hi => sub_le_self _ (hq i hi).1⟩

/-- Geometric local errors propagate through the sieve. The conclusion
holds for soft events in [0,1], and includes the case t = 0. -/
theorem sift (X : Finset Ω) (S : Finset ι) (t : ℕ) (w : Ω → ℝ)
    (b : ι → Ω → ℝ) (q : ι → ℝ) {c A W : ℝ}
    (hw : ∀ x ∈ X, 0 ≤ w x) (hc : 0 ≤ c) (hA : 0 ≤ A) (hW : 0 ≤ W)
    (hb : ∀ i ∈ S, ∀ x ∈ X, b i x ∈ Set.Icc (0:ℝ) 1)
    (hq : ∀ i ∈ S, q i ∈ Set.Icc (0:ℝ) 1)
    (localErr : ∀ D ⊆ S, D.card ≤ t →
      |(∑ x ∈ X, w x * ∏ i ∈ D, b i x) - c * ∏ i ∈ D, q i| ≤ A * W^D.card) :
    |(∑ x ∈ X, w x * ∏ i ∈ S, (1 - b i x)) - c * ∏ i ∈ S, (1 - q i)| ≤
      A * (1 + S.card * W)^t + c * elem S t q := by
  classical
  induction S using Finset.induction_on generalizing t w c A with
  | empty =>
    have e := localErr ∅ (by simp) (by simp)
    have h : 0 ≤ c * elem ∅ t q :=
      mul_nonneg hc (elem_nonneg (fun _ h => (hq _ h).1) t)
    simpa using e.trans (le_add_of_nonneg_right h)
  | @insert i S hi ih =>
    cases t with
    | zero =>
      have e : (∑ x ∈ X, w x) - c ≤ A := by
        simpa using le_of_abs_le (localErr ∅ (by simp) (by simp))
      have p (x : Ω) (hx : x ∈ X) :=
        bounded_prod (S := insert i S) (q := fun j => b j x) (fun j hj => hb j hj x hx)
      have r := bounded_prod hq
      simp only [pow_zero, elem_zero, mul_one]
      apply abs_sub_le_iff.mpr
      constructor
      · refine (sub_le_self _ (mul_nonneg hc r.1)).trans ?_
        exact (sum_le_sum fun x hx => mul_le_of_le_one_right (hw x hx) (p x hx).2).trans
          (sub_le_iff_le_add.mp e)
      · have l := sum_nonneg (s := X)
          (fun x hx => mul_nonneg (hw x hx) (p x hx).1)
        exact (sub_le_self _ l).trans ((mul_le_of_le_one_right hc r.2).trans
          (le_add_of_nonneg_left hA))
    | succ t =>
      have hsub : S ⊆ insert i S := subset_insert _ _
      have hb' := fun j (hj : j ∈ S) => hb j (hsub hj)
      have hq' := fun j (hj : j ∈ S) => hq j (hsub hj)
      have h1 := ih (t+1) w hw hc hA hb' hq'
        (fun D hD ht => localErr D (hD.trans hsub) ht)
      have h2 := ih t (fun x => w x * b i x)
        (fun x hx => mul_nonneg (hw x hx) (hb i (mem_insert_self _ _) x hx).1)
        (mul_nonneg hc (hq i (mem_insert_self _ _)).1) (mul_nonneg hA hW) hb' hq'
        (by
          intro D hD ht
          have hn : i ∉ D := fun h => hi (hD h)
          have hd := localErr (insert i D) (insert_subset (mem_insert_self _ _) (hD.trans hsub))
            (by rw [card_insert_of_notMem hn]; omega)
          simpa only [prod_insert hn, card_insert_of_notMem hn, pow_succ', mul_assoc] using hd)
      have disc :
          (∑ x ∈ X, w x * ∏ j ∈ insert i S, (1-b j x)) - c * ∏ j ∈ insert i S, (1-q j) =
          ((∑ x ∈ X, w x * ∏ j ∈ S, (1-b j x)) - c * ∏ j ∈ S, (1-q j)) -
          ((∑ x ∈ X, w x * b i x * ∏ j ∈ S, (1-b j x)) - c * q i * ∏ j ∈ S, (1-q j)) := by
        simp only [prod_insert hi, sub_mul, mul_sub, one_mul, sum_sub_distrib, mul_assoc]
        ring
      rw [disc, elem_insert hi, card_insert_of_notMem hi, Nat.cast_add, Nat.cast_one]
      refine (abs_sub _ _).trans ((add_le_add h1 h2).trans ?_)
      linarith only [arithmetic (n := S.card) (t := t) hA hW]

private theorem indicator_count (X : Finset Ω) (D : Finset ι)
    (B : ι → Ω → Prop) [∀ i, DecidablePred (B i)] (M : ℝ) :
    (∑ x ∈ X, (1/M) * ∏ i ∈ D, (if B i x then (1:ℝ) else 0)) =
      ((X.filter (fun x => ∀ i ∈ D, B i x)).card : ℝ) / M := by
  simp_rw [prod_ite_zero, prod_const_one]
  rw [← mul_sum, sum_boole]
  ring

/-- A concrete counting version of the sieve. Apply it with X the points
of the tile in a prescribed residue class, M the size of the whole tile,
and B i x the condition that x belongs to the prime ideal i. -/
theorem sift_card (X : Finset Ω) (S : Finset ι) (t : ℕ)
    (B : ι → Ω → Prop) [∀ i, DecidablePred (B i)] (q : ι → ℝ)
    {M c A W : ℝ} (hM : 0 ≤ M) (hc : 0 ≤ c) (hA : 0 ≤ A) (hW : 0 ≤ W)
    (hq : ∀ i ∈ S, q i ∈ Set.Icc (0:ℝ) 1)
    (localErr : ∀ D ⊆ S, D.card ≤ t →
      |((X.filter (fun x => ∀ i ∈ D, B i x)).card : ℝ) / M - c * ∏ i ∈ D, q i| ≤
        A * W ^ D.card) :
    |((X.filter (fun x => ∀ i ∈ S, ¬ B i x)).card : ℝ) / M - c * ∏ i ∈ S, (1-q i)| ≤
      A * (1 + S.card * W)^t + c * elem S t q := by
  have h := sift X S t (fun _ => 1 / M) (fun i x => if B i x then (1:ℝ) else 0) q
    (fun _ _ => by positivity) hc hA hW (by intro i _ x _; by_cases hi : B i x <;> simp [hi]) hq
    (by
      intro D hD ht
      rw [indicator_count]
      exact localErr D hD ht)
  have hi (i : ι) (x : Ω) : 1 - (if B i x then (1:ℝ) else 0) =
      (if ¬ B i x then (1:ℝ) else 0) := by by_cases h' : B i x <;> simp [h']
  simp_rw [hi] at h
  rw [indicator_count X S (fun i x => ¬B i x)] at h
  exact h

/-- Choose a single sequence achieving every fixed precision eventually.
The candidate type may depend on t. No compatibility of the witnesses at
different precisions is required. -/
theorem diagonal {Y : ℕ → Type*} [∀ t, Nonempty (Y t)]
    (good : ∀ t, ℕ → Y t → Prop)
    (mono : ∀ t i j y, i ≤ j → good t j y → good t i y)
    (available : ∀ i, ∀ᶠ t in atTop, ∃ y, good t i y) :
    ∃ f : ∀ t, Y t, ∀ i, ∀ᶠ t in atTop, good t i (f t) := by
  classical
  have haveAt (t : ℕ) :
      ∃ y, ∀ i ≤ t, (∃ u, good t i u) → good t i y := by
    let T := (range (t+1)).filter (fun i => ∃ u, good t i u)
    by_cases h : T.Nonempty
    · have hm := (mem_filter.mp (T.max'_mem h)).2
      obtain ⟨y, hy⟩ := hm
      refine ⟨y, fun i hi hu => mono t i (T.max' h) y ?_ hy⟩
      exact T.le_max' _ (mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hi), hu⟩)
    · refine ⟨Classical.arbitrary _, fun i hi hu => ?_⟩
      exact False.elim (h ⟨i, mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hi), hu⟩⟩)
  choose f hf using haveAt
  refine ⟨f, fun i => ?_⟩
  filter_upwards [eventually_ge_atTop i, available i] with t ht hy
  exact hf t i ht hy

end TileSieve
#print axioms TileSieve.elem_insert
#print axioms TileSieve.sift
#print axioms TileSieve.sift_card
#print axioms TileSieve.diagonal
