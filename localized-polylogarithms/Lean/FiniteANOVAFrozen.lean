import FiniteANOVAModel
import ContinuumPositive

/-!
# Testing the frozen forms on subsets of the original labels

The surviving labels are indexed by any injection e. The omitted
coordinates are fixed, and a component remains live precisely when
its support contains all omitted coordinates. No branch has to check
a form with more than n frozen coordinates.
-/
noncomputable section
open Finset MeasureTheory MarginalControl
namespace FiniteANOVA
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 200000

variable {m n k : ℕ} {J : Type} [Fintype J]

def fixedSet (e : Fin k ↪ Fin m) : Finset (Fin m) := univ \ univ.map e

theorem fixed_card (e : Fin k ↪ Fin m) : (fixedSet e).card = m - k := by
  rw [fixedSet, card_sdiff_of_subset (subset_univ _), card_map, card_univ, card_univ,
    Fintype.card_fin, Fintype.card_fin]

theorem free_not_fixed (e : Fin k ↪ Fin m) (i : Fin k) : e i ∉ fixedSet e :=
  fun h => (mem_sdiff.mp h).2 (mem_map.mpr ⟨i,mem_univ _,rfl⟩)

theorem fixed_insert (e : Fin (k+1) ↪ Fin m) (i : Fin (k+1)) :
    fixedSet (i.succAboveEmb.trans e) = insert (e i) (fixedSet e) := by
  ext j
  by_cases h : ∃ a, e a = j
  · obtain ⟨a,rfl⟩ := h
    induction a using i.succAboveCases with
    | x =>
      rw [mem_insert]
      refine iff_of_true (mem_sdiff.mpr ⟨mem_univ _,?_⟩) (Or.inl rfl)
      intro hn
      obtain ⟨a,_,ha⟩ := mem_map.mp hn
      exact Fin.succAbove_ne i a (e.injective ha)
    | p a =>
      refine iff_of_false (free_not_fixed (i.succAboveEmb.trans e) a) ?_
      exact fun ha => (mem_insert.mp ha).elim
        (fun he => Fin.succAbove_ne i a (e.injective he)) (free_not_fixed e _)
  · have hj : j ∈ fixedSet e := mem_sdiff.mpr ⟨mem_univ _, fun he => by
      obtain ⟨a,_,ha⟩ := mem_map.mp he; exact h ⟨a,ha⟩⟩
    refine iff_of_true (mem_sdiff.mpr ⟨mem_univ _,?_⟩) (mem_insert_of_mem hj)
    intro he
    obtain ⟨a,_,ha⟩ := mem_map.mp he
    exact h ⟨i.succAbove a,ha⟩

omit [Fintype J] in
theorem live_size (e : Fin k ↪ Fin m) (b : Index J m n)
    (hb : fixedSet e ⊆ b.2.val) :
    (b.2.val \ fixedSet e).card ≤ n - (fixedSet e).card := by
  rw [card_sdiff_of_subset hb]
  exact Nat.sub_le_sub_right b.2.property _

omit [Fintype J] in
theorem live_union (e : Fin k ↪ Fin m) (b d : Index J m n)
    (hb : fixedSet e ⊆ b.2.val) (hd : fixedSet e ⊆ d.2.val) :
    (b.2.val ∪ d.2.val).card + (fixedSet e).card ≤ 2*n := by
  have h := card_le_card (subset_inter hb hd)
  have he := card_union_add_card_inter b.2.val d.2.val
  have hb' := b.2.property
  have hd' := d.2.property
  omega

variable {X : Fin m → Type} [∀ i, MeasurableSpace (X i)]
    (μ : ∀ i, Measure (X i))
    (K : (∀ i, X i) → Index J m n → Index J m n → ℝ)

/-- The map u places its free variables in precisely the slots of e,
and is constant in all other slots. All frozen values are allowed. -/
def PositiveSlices : Prop :=
  ∀ {k : ℕ} (e : Fin k ↪ Fin m), (fixedSet e).card ≤ n →
  ∀ u : (∀ j, X (e j)) → (∀ j, X j), (∀ z i, u z (e i) = z i) →
    (∀ j ∈ fixedSet e, ∀ z y, u z j = u y j) →
    ∀ v : (∀ j, X (e j)) → Index J m n → ℝ,
    Continuum.Centered (fun j => μ (e j)) (fun b => fixedSet e ⊆ b.2.val)
      (fun i b => e i ∈ b.2.val) v →
    0 < (∫ z, sizeSq (v z) ∂Measure.pi (fun j => μ (e j))) →
    0 < ∫ z, quadratic (K (u z)) (v z) ∂Measure.pi (fun j => μ (e j))

variable {μ K}

theorem PositiveSlices.build (h : PositiveSlices μ K)
    (e : Fin k ↪ Fin m) (hcard : (fixedSet e).card ≤ n)
    (live : Index J m n → Prop) (hl : ∀ b, live b ↔ fixedSet e ⊆ b.2.val)
    {S : Type} (u : S → (∀ j, X (e j)) → (∀ j, X j))
    (hu : ∀ s z i, u s z (e i) = z i)
    (hf : ∀ s j, j ∈ fixedSet e → ∀ z y, u s z j = u s y j) :
    Continuum.Frozen (fun j => μ (e j)) live (fun i b => e i ∈ b.2.val)
      (fun s z => K (u s z)) := by
  have strict : Continuum.Strict (fun j => μ (e j)) live (fun i b => e i ∈ b.2.val)
      (fun s z => K (u s z)) := by
    rw [show live = (fun b => fixedSet e ⊆ b.2.val) from funext fun b => propext (hl b)]
    exact fun s => h e hcard (u s) (hu s) (hf s)
  induction k generalizing S live with
  | zero => exact .leaf strict (fun _ _ i => Fin.elim0 i)
  | succ k ih =>
    by_cases hfull : (fixedSet e).card = n
    · refine .leaf strict fun b hb i hi => ?_
      have hsub := insert_subset hi ((hl b).mp hb)
      have hc := (card_le_card hsub).trans b.2.property
      rw [card_insert_of_notMem (free_not_fixed e i),hfull] at hc
      omega
    refine .step strict fun i => ?_
    let e' := i.succAboveEmb.trans e
    let u' := fun (p : S × X (e i)) (z : ∀ j, X (e' j)) =>
      u p.1 (Continuum.insert (fun j => X (e j)) i (z,p.2))
    have hcard' : (fixedSet e').card ≤ n := by
      rw [fixed_insert,card_insert_of_notMem (free_not_fixed e i)]
      omega
    have hl' (b : Index J m n) : live b ∧ e i ∈ b.2.val ↔ fixedSet e' ⊆ b.2.val := by
      rw [hl, fixed_insert, insert_subset_iff, and_comm]
    have hu' (p : S × X (e i)) (z : ∀ j, X (e' j)) (a : Fin k) :
        u' p z (e' a) = z a := by
      unfold u'
      refine (hu _ _ (i.succAbove a)).trans ?_
      rw [Continuum.insert_apply, Fin.insertNth_apply_succAbove]
    have hf' (p : S × X (e i)) (j : Fin m) (hj : j ∈ fixedSet e')
        (z y : ∀ a, X (e' a)) : u' p z j = u' p y j := by
      rw [fixed_insert] at hj
      rcases mem_insert.mp hj with rfl | hj'
      · unfold u'
        rw [hu,hu,Continuum.insert_apply,Continuum.insert_apply,
          Fin.insertNth_apply_same,Fin.insertNth_apply_same]
      · exact hf p.1 j hj' _ _
    exact ih e' hcard' _ hl' u' hu' hf' (by
      rw [show (fun b => live b ∧ e i ∈ b.2.val) = (fun b => fixedSet e' ⊆ b.2.val)
        from funext fun b => propext (hl' b)]
      exact fun s => h e' hcard' (u' s) (hu' s) (hf' s))

theorem PositiveSlices.frozen (h : PositiveSlices μ K) :
    Continuum.Frozen μ (fun _ => True) (fun i b => i ∈ b.2.val) (fun _ : Unit => K) := by
  let e := Function.Embedding.refl (Fin m)
  have he : fixedSet e = ∅ := card_eq_zero.mp (by rw [fixed_card, Nat.sub_self])
  exact h.build e (by simp [he]) (fun _ => True) (by simp [he]) (fun _ : Unit => id)
    (fun _ _ _ => rfl) (by simp [he])

variable [∀ i, IsProbabilityMeasure (μ i)]
    [∀ i, TopologicalSpace (X i)] [∀ i, CompactSpace (X i)]
    [∀ i, SecondCountableTopology (X i)] [∀ i, OpensMeasurableSpace (X i)]

theorem PositiveSlices.lower (h : PositiveSlices μ K)
    (hc : ∀ a b, Continuous (fun z => K z a b))
    (hs : ∀ z a b, K z b a = K z a b) :
    ∃ γ : ℝ, 0 < γ ∧ Lower μ K γ := by
  obtain ⟨γ,hγ,hb⟩ := h.frozen.coercive (fun a b => (hc a b).comp continuous_snd)
    (fun _ => hs)
  exact ⟨γ,hγ,fun v hv => ⟨CellCoercivity.continuous_integrable _ _ hc hv.sq, hb () v hv⟩⟩

end FiniteANOVA

#print axioms FiniteANOVA.live_size
#print axioms FiniteANOVA.live_union
#print axioms FiniteANOVA.PositiveSlices.frozen
#print axioms FiniteANOVA.PositiveSlices.lower
