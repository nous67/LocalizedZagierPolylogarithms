import Mathlib

/-!
# Simultaneous descent and a split rational filtration

Let E be a coefficient space over ℚ. Its rational symbol maps S i obey
D i ∘ S (i+1) = S i. Row zero is the scalar extension of S 0. Subsequent
rows use real period maps on the extended symbol spaces. No rationality of
period values is assumed. Each period only needs to be injective on the
kernel of its own extended differential.

At every level the supported rational cycles form an explicit direct
summand of the preceding rational coefficient kernel. This splitting need
not be canonical. All real prefix kernels, and rank changes over arbitrary
intervals of weights, are then determined over ℚ.
-/
noncomputable section
namespace RankTower
open Module
open scoped TensorProduct

variable {E : Type*} [AddCommGroup E] [Module ℚ E]
    {U W : ℕ → Type*} [∀ i, AddCommGroup (U i)] [∀ i, Module ℚ (U i)]
    [∀ i, AddCommGroup (W i)] [∀ i, Module ℝ (W i)]
    (D : ∀ i, U (i+1) →ₗ[ℚ] U i)
    (S : ∀ i, E →ₗ[ℚ] U i)
    (P : ∀ i, (ℝ ⊗[ℚ] U (i+1)) →ₗ[ℝ] W i)

def supported (i : ℕ) : Submodule ℚ (U (i+1)) :=
  LinearMap.ker (D i) ⊓ LinearMap.range (S (i+1))

/-- Lifting a supported cycle back to the preceding coefficient kernel.
The first factor stays fixed, the second records the new symbol. -/
theorem split (i : ℕ) (h : (D i).comp (S (i+1)) = S i) :
    ∃ e : (LinearMap.ker (S (i+1)) × supported D S i) ≃ₗ[ℚ] LinearMap.ker (S i),
      (∀ x, (e (x,0)).val = x.val) ∧
      (∀ x y, S (i+1) (e (x,y)).val = y.val) := by
  let A := supported D S i
  let j := S (i+1)
  let k := S i
  let f : LinearMap.ker k →ₗ[ℚ] A :=
    (j.domRestrict (LinearMap.ker k)).codRestrict A (fun x =>
      ⟨show (D i ∘ₗ S (i+1)) x.val = 0 by rw [h]; exact x.property, x.val, rfl⟩)
  have hf : Function.Surjective f := by
    rintro ⟨y,hy⟩
    obtain ⟨x,hx⟩ := hy.2
    have hx' : k x = 0 := by
      change S i x = 0
      rw [← h, LinearMap.comp_apply, hx]
      exact hy.1
    exact ⟨⟨x,hx'⟩, Subtype.ext hx⟩
  obtain ⟨g,hg⟩ := f.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hf)
  have hsec (y : A) : j (g y).val = y.val :=
    congrArg Subtype.val (LinearMap.congr_fun hg y)
  let l : (LinearMap.ker j × A) →ₗ[ℚ] E :=
    ((LinearMap.ker j).subtype.comp (LinearMap.fst ℚ _ _)) +
    ((LinearMap.ker k).subtype.comp (g.comp (LinearMap.snd ℚ _ _)))
  have hl (p : LinearMap.ker j × A) : j (l p) = p.2.val := by
    change j (p.1.val + (g p.2).val) = _
    rw [map_add, show j p.1.val = 0 from p.1.property, hsec, zero_add]
  let r := l.codRestrict (LinearMap.ker k) (fun p => by
    change S i (l p) = 0
    rw [← h, LinearMap.comp_apply, show S (i+1) (l p) = p.2.val from hl p]
    exact p.2.property.1)
  have hr : Function.Bijective r := by
    constructor
    · rintro ⟨x,y⟩ ⟨x',y'⟩ he
      have hxy : l (x,y) = l (x',y') := congrArg Subtype.val he
      have hy : y = y' := Subtype.ext ((hl (x,y)).symm.trans
        ((congrArg j hxy).trans (hl (x',y'))))
      subst y'
      change x.val + (g y).val = x'.val + (g y).val at hxy
      exact Prod.ext (Subtype.ext (add_right_cancel hxy)) rfl
    · intro z
      have hz : j (z.val - (g (f z)).val) = 0 := by
        rw [map_sub, hsec]
        exact sub_self _
      refine ⟨(⟨_,hz⟩, f z), Subtype.ext ?_⟩
      exact sub_add_cancel _ _
  refine ⟨LinearEquiv.ofBijective r hr, ?_, fun x y => hl (x,y)⟩
  intro x
  change x.val + (g 0).val = x.val
  rw [map_zero]
  exact add_zero _

def row (i : ℕ) := (P i).comp ((S (i+1)).baseChange ℝ)

def rows (n : ℕ) : (ℝ ⊗[ℚ] E) →ₗ[ℝ] ((ℝ ⊗[ℚ] U 0) × (∀ i : Fin n, W i.val)) :=
  ((S 0).baseChange ℝ).prod (LinearMap.pi (fun i : Fin n => row S P i.val))

theorem prefix_zero (n : ℕ) (x : ℝ ⊗[ℚ] E) :
    rows S P n x = 0 ↔ (S 0).baseChange ℝ x = 0 ∧ ∀ i, i < n → row S P i x = 0 := by
  constructor
  · intro h
    exact ⟨congrArg Prod.fst h, fun i hi => congrFun (congrArg Prod.snd h) ⟨i,hi⟩⟩
  · rintro ⟨h,h'⟩
    exact Prod.ext h (funext (fun i => h' i.val i.isLt))

variable {N : ℕ}
  (compat : ∀ i, i < N → (D i).comp (S (i+1)) = S i)
  (sep : ∀ i, i < N → ∀ u, (D i).baseChange ℝ u = 0 → P i u = 0 → u = 0)

include compat sep in
theorem detect (n : ℕ) (hn : n ≤ N) (x : ℝ ⊗[ℚ] E) :
    rows S P n x = 0 ↔ (S n).baseChange ℝ x = 0 := by
  induction n with
  | zero => simp [prefix_zero]
  | succ n ih =>
    have h := compat n hn
    have e : (D n).baseChange ℝ ((S (n+1)).baseChange ℝ x) = (S n).baseChange ℝ x := by
      rw [← LinearMap.comp_apply, ← LinearMap.baseChange_comp, h]
    rw [prefix_zero]
    constructor
    · rintro ⟨h₀,h₁⟩
      apply sep n hn
      · rw [e]
        exact (ih (by omega)).mp ((prefix_zero S P n x).mpr ⟨h₀, fun i hi => h₁ i (by omega)⟩)
      · exact h₁ n (by omega)
    · intro hs
      have prev := (prefix_zero S P n x).mp ((ih (by omega)).mpr
        (e.symm.trans (by rw [hs, map_zero])))
      refine ⟨prev.1, fun i hi => ?_⟩
      by_cases hh : i = n
      · subst i
        rw [row, LinearMap.comp_apply, hs, map_zero]
      · exact prev.2 i (by omega)

include compat sep in
theorem descent (n : ℕ) (hn : n ≤ N) :
    LinearMap.ker (rows S P n) =
      LinearMap.range ((LinearMap.ker (S n)).subtype.baseChange ℝ) := by
  apply SetLike.ext
  intro x
  rw [LinearMap.mem_ker, detect D S P compat sep n hn]
  exact Module.Flat.lTensor_exact ℝ (LinearMap.exact_subtype_ker_map (S n)) x

include compat sep in
theorem nullity (n : ℕ) (hn : n ≤ N) :
    finrank ℝ (LinearMap.ker (rows S P n)) = finrank ℚ (LinearMap.ker (S n)) := by
  have hi : Function.Injective ((LinearMap.ker (S n)).subtype.baseChange ℝ) :=
    Module.Flat.lTensor_preserves_injective_linearMap (M := ℝ)
      (LinearMap.ker (S n)).subtype (fun _ _ h => Subtype.ext h)
  rw [descent D S P compat sep n hn, LinearMap.finrank_range_of_inj hi]
  exact Module.finrank_baseChange

/- The entire new image on the preceding kernel is the period image of the
supported rational cycles after extension of scalars. Neither a full-rank
hypothesis nor a finite-dimensional ambient target is required. -/
include compat sep in
theorem attainable (i : ℕ) (hi : i < N) :
    LinearMap.range ((row S P i).domRestrict (LinearMap.ker (rows S P i))) =
      LinearMap.range ((P i).comp ((supported D S i).subtype.baseChange ℝ)) := by
  let K := LinearMap.ker (S i)
  let A := supported D S i
  let f : K →ₗ[ℚ] A := ((S (i+1)).domRestrict K).codRestrict A (fun x =>
    ⟨show (D i ∘ₗ S (i+1)) x.val = 0 by rw [compat i hi]; exact x.property, x.val, rfl⟩)
  obtain ⟨e,_,he⟩ := split D S i (compat i hi)
  let g : A →ₗ[ℚ] K := e.toLinearMap.comp (LinearMap.inr ℚ _ _)
  have heq : f.comp g = LinearMap.id := by
    apply LinearMap.ext
    intro y
    exact Subtype.ext (he 0 y)
  have hf : (S (i+1)).comp K.subtype = A.subtype.comp f := rfl
  have hg : (S (i+1)).comp (K.subtype.comp g) = A.subtype := by
    rw [← LinearMap.comp_assoc, hf, LinearMap.comp_assoc, heq, LinearMap.comp_id]
  have hK : LinearMap.ker (rows S P i) = LinearMap.range (K.subtype.baseChange ℝ) :=
    descent D S P compat sep i hi.le
  apply SetLike.ext
  intro w
  constructor
  · rintro ⟨x, rfl⟩
    obtain ⟨z,hz⟩ := show x.val ∈ LinearMap.range (K.subtype.baseChange ℝ) from hK ▸ x.property
    refine ⟨f.baseChange ℝ z, ?_⟩
    change P i (A.subtype.baseChange ℝ (f.baseChange ℝ z)) = P i ((S (i+1)).baseChange ℝ x.val)
    rw [← hz]
    have hr := congrArg (fun L : K →ₗ[ℚ] U (i+1) => L.baseChange ℝ) hf
    dsimp only at hr
    rw [LinearMap.baseChange_comp, LinearMap.baseChange_comp] at hr
    exact congrArg (P i) (LinearMap.congr_fun hr.symm z)
  · rintro ⟨y, rfl⟩
    let x := K.subtype.baseChange ℝ (g.baseChange ℝ y)
    have hx : x ∈ LinearMap.ker (rows S P i) := hK.symm ▸
      (show x ∈ LinearMap.range (K.subtype.baseChange ℝ) from ⟨_,rfl⟩)
    refine ⟨⟨x,hx⟩, ?_⟩
    change P i ((S (i+1)).baseChange ℝ (K.subtype.baseChange ℝ (g.baseChange ℝ y))) =
      P i (A.subtype.baseChange ℝ y)
    have hr := congrArg (fun L : A →ₗ[ℚ] U (i+1) => L.baseChange ℝ) hg
    dsimp only at hr
    rw [LinearMap.baseChange_comp, LinearMap.baseChange_comp] at hr
    exact congrArg (P i) (LinearMap.congr_fun hr y)

variable [FiniteDimensional ℚ E] [FiniteDimensional ℝ (ℝ ⊗[ℚ] E)]

include compat sep in
theorem step (i : ℕ) (hi : i < N) :
    finrank ℝ (LinearMap.range (rows S P (i+1))) =
      finrank ℝ (LinearMap.range (rows S P i)) + finrank ℚ (supported D S i) := by
  haveI : FiniteDimensional ℚ (supported D S i) :=
    FiniteDimensional.of_injective (Submodule.inclusion
      (show supported D S i ≤ LinearMap.range (S (i+1)) from inf_le_right))
        (Submodule.inclusion_injective _)
  obtain ⟨e,_,_⟩ := split D S i (compat i hi)
  have h := e.finrank_eq
  rw [Module.finrank_prod] at h
  have h₁ := LinearMap.finrank_range_add_finrank_ker (rows S P (i+1))
  have h₂ := LinearMap.finrank_range_add_finrank_ker (rows S P i)
  rw [nullity D S P compat sep (i+1) hi] at h₁
  rw [nullity D S P compat sep i hi.le] at h₂
  omega

include compat sep in
theorem interval (i r : ℕ) (hi : i + r ≤ N) :
    finrank ℝ (LinearMap.range (rows S P (i+r))) =
      finrank ℝ (LinearMap.range (rows S P i)) +
      ∑ j ∈ Finset.range r, finrank ℚ (supported D S (i+j)) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Nat.add_succ, step D S P compat sep (i+r) hi, ih (by omega),
      Finset.sum_range_succ, Nat.add_assoc]

end RankTower
#print axioms RankTower.split
#print axioms RankTower.descent
#print axioms RankTower.interval
#print axioms RankTower.attainable

