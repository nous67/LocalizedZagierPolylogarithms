import GoncharovTensorDepth

/-!
# Lower-period corrections in the simultaneous tensor space

At fixed total weight a term of lower period weight has a longer tail.
Moving it to a higher period weight strictly shortens the tail. The
coefficients may be arbitrary linear maps on raw tensor products. On
diagonal tensors they must give scalar multiples of shorter pure powers
to preserve the prescribed subspace.
-/

noncomputable section
open NumberField PeriodCriterion DirectSymbol Goncharov Finset
open scoped Classical TensorProduct
namespace GoncharovTensor
set_option maxHeartbeats 5900000
set_option synthInstance.maxHeartbeats 440000
set_option synthInstance.maxSize 710
set_option maxRecDepth 4200

variable (F : Type) [Field F] [NumberField F] (i : ℕ)

abbrev Coeff := ∀ (_ : PeriodCriterion.Index F i) (r : Deg i)
    (_ : PeriodCriterion.Index F i) (s : Deg i),
    TensorPower ℝ r.val (RealLog F) →ₗ[ℝ] TensorPower ℝ s.val (RealLog F)

def allowed (j : PeriodCriterion.Index F i) (r : Deg i)
    (k : PeriodCriterion.Index F i) (s : Deg i) : Prop :=
  j ≠ base F i ∧ k ≠ base F i ∧ weight F i j + r.val = weight F i k + s.val ∧
    weight F i k + s.val ≤ i+2 ∧ s.val < r.val

variable (C : Coeff F i)

def Diagonal : Prop :=
  ∀ j r k s, allowed F i j r k s → ∀ p : RealLog F, ∃ a : ℝ,
    C j r k s (pure r.val p) = a • pure s.val p

def readTail (j : PeriodCriterion.Index F i) (r : Deg i) :
    Target F i →ₗ[ℝ] TensorPower ℝ r.val (RealLog F) where
  toFun x := x.2 j r
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def entry (k : PeriodCriterion.Index F i) (s : Deg i) :
    Target F i →ₗ[ℝ] TensorPower ℝ s.val (RealLog F) :=
  ∑ j : PeriodCriterion.Index F i, ∑ r : Deg i,
    if allowed F i j r k s then (C j r k s).comp (readTail F i j r) else 0

def correction : Module.End ℝ (Target F i) :=
  ∑ k : PeriodCriterion.Index F i, ∑ s : Deg i, (putTail F i k s).comp (entry F i C k s)

theorem entry_apply (x : Target F i) (k : PeriodCriterion.Index F i) (s : Deg i) :
    entry F i C k s x = ∑ j : PeriodCriterion.Index F i, ∑ r : Deg i,
      if allowed F i j r k s then C j r k s (x.2 j r) else 0 := by
  simp only [entry, LinearMap.sum_apply]
  refine sum_congr rfl fun j _ => sum_congr rfl fun r _ => ?_
  split <;> rfl

theorem correction_apply (x : Target F i) :
    correction F i C x =
      ∑ k : PeriodCriterion.Index F i, ∑ s : Deg i, putTail F i k s (entry F i C k s x) := by
  simp only [correction, LinearMap.sum_apply, LinearMap.comp_apply]

theorem correction_bottom (x : Target F i) : (correction F i C x).1 = 0 := by
  simp [correction_apply, Prod.fst_sum, putTail]

theorem correction_tail (x : Target F i) (k : PeriodCriterion.Index F i) (s : Deg i) :
    (correction F i C x).2 k s = ∑ j : PeriodCriterion.Index F i, ∑ r : Deg i,
      if allowed F i j r k s then C j r k s (x.2 j r) else 0 := by
  simp only [correction_apply, Prod.snd_sum, Finset.sum_apply]
  rw [sum_eq_single_of_mem k (mem_univ _)]
  · rw [sum_eq_single_of_mem s (mem_univ _)]
    · simp [putTail, entry_apply]
    · intro t _ ht
      simp [putTail,Ne.symm ht]
  · intro j _ hj
    simp [putTail,Ne.symm hj]

omit [NumberField F] in
theorem weight_ge_two (j : PeriodCriterion.Index F i) (hj : j ≠ base F i) :
    2 ≤ weight F i j := by
  rcases j with (_|⟨m,σ⟩)|σ
  · exact (hj rfl).elim
  · simp [weight]
  · simp [weight]

theorem correction_support (x : Target F i) (n : ℕ)
    (k : PeriodCriterion.Index F i) (s : Deg i) (hs : i < s.val + (n+1)) :
    ((correction F i C ^ (n+1)) x).2 k s = 0 := by
  induction n generalizing k s with
  | zero =>
    rw [pow_one, correction_tail]
    refine sum_eq_zero fun j _ => sum_eq_zero fun r _ => ?_
    split
    · next h =>
      have hj := weight_ge_two F i j h.1
      rcases h with ⟨_,_,he,hw,hr⟩
      omega
    · rfl
  | succ n ih =>
    rw [pow_succ',Module.End.mul_apply,correction_tail]
    refine sum_eq_zero fun j _ => sum_eq_zero fun r _ => ?_
    split
    · next h =>
      have hr := h.2.2.2.2
      rw [ih j r (by omega), map_zero]
    · rfl

theorem correction_pow : correction F i C ^ (i+1) = 0 := by
  apply LinearMap.ext
  intro x
  refine Prod.ext ?_ (funext fun k => funext fun s => correction_support F i C x i k s (by omega))
  rw [pow_succ', Module.End.mul_apply, correction_bottom]
  rfl

theorem correction_local : ∀ x ∈ space F i, ∃ n : ℕ, (correction F i C ^ n) x = 0 :=
  fun _ _ => ⟨i+1,by rw [correction_pow,LinearMap.zero_apply]⟩

private theorem bijective_of_nilpotent {V : Type*} [AddCommGroup V] [Module ℝ V]
    (T : Module.End ℝ V) (h : IsNilpotent T) :
    Function.Bijective (1 + T : Module.End ℝ V) :=
  (Module.End.isUnit_iff _).mp h.isUnit_one_add

theorem correction_bijective :
    Function.Bijective (1 + correction F i C : Module.End ℝ (Target F i)) := by
  have hn : IsNilpotent (correction F i C) := ⟨i+1,correction_pow F i C⟩
  exact bijective_of_nilpotent _ hn

omit [NumberField F] in
theorem block_tail {x : Target F i} (hx : x ∈ blocks F i)
    (j : PeriodCriterion.Index F i) (r : Deg i) :
    x.2 j r = 0 ∨ ∃ p, x.2 j r = pure r.val p := by
  rcases hx with ⟨s,q,p,_,rfl⟩|⟨k,s,p,_,_,rfl⟩
  · left
    simp [putBottom]
  · by_cases hj : j = k
    · subst k
      by_cases hr : r = s
      · subst s
        right
        exact ⟨p, by simp [putTail]⟩
      · left
        simp [putTail,hr]
    · left
      simp [putTail,hj]

variable (hd : Diagonal F i C)
include hd

theorem correction_preserves : ∀ x ∈ space F i, correction F i C x ∈ space F i := by
  suffices space F i ≤ (space F i).comap (correction F i C) from fun _ hx => this hx
  apply Submodule.span_le.mpr
  intro x hx
  change correction F i C x ∈ space F i
  rw [correction_apply]
  refine (space F i).sum_mem fun k _ => (space F i).sum_mem fun s _ => ?_
  rw [entry_apply,map_sum]
  refine (space F i).sum_mem fun j _ => ?_
  rw [map_sum]
  refine (space F i).sum_mem fun r _ => ?_
  split
  · next h =>
    rcases block_tail F i hx j r with hz|⟨p,hp⟩
    · rw [hz,map_zero,map_zero]
      exact Submodule.zero_mem _
    · obtain ⟨a,ha⟩ := hd j r k s h p
      rw [hp,ha,map_smul]
      exact (space F i).smul_mem a
        (Submodule.subset_span (s:=blocks F i) (Or.inr ⟨k,s,p,h.2.1,h.2.2.2.1,rfl⟩))
  · rw [map_zero]
    exact Submodule.zero_mem _

theorem correction_invariant :
    (space F i).map (1 + correction F i C) = space F i :=
  Goncharov.unipotent _ _ (correction_preserves F i C hd)
    (correction_local F i C)

variable {η : ℝ} (hη : 0 < η)
include hη

theorem correction_span :
    Submodule.span ℝ (Set.range fun x : Points F η =>
      (1 + correction F i C) (matrixColumn F i x.val)) = space F i := by
  have h := correction_invariant F i C hd
  rw [← simultaneous F i hη, Submodule.map_span, ← Set.range_comp] at h
  exact h.trans (simultaneous F i hη)

theorem correction_rational {M : Type*} [AddCommGroup M] [Module ℚ M]
    (u : Points F η → M)
    (A : (ℝ ⊗[ℚ] M) →ₗ[ℝ] Target F i) (hA : Function.Injective A)
    (hh : LinearMap.range A ≤ space F i)
    (ha : ∀ x, A ((1:ℝ) ⊗ₜ[ℚ] u x) = (1+correction F i C) (matrixColumn F i x.val)) :
    LinearMap.range A = space F i ∧ Submodule.span ℚ (Set.range u) = ⊤ :=
  rational_corrected F i hη _ (correction_preserves F i C hd)
    (correction_local F i C) u A hA hh ha

end GoncharovTensor
#print axioms GoncharovTensor.correction_pow
#print axioms GoncharovTensor.correction_bijective
#print axioms GoncharovTensor.correction_preserves
#print axioms GoncharovTensor.correction_span
#print axioms GoncharovTensor.correction_rational
