import DirectSymbol

/-!
# Finite logarithmic support

Every pair in the realification of the rational multiplicative group
is spanned by the logarithms of a common finite set of algebraic integers.
This uses no restriction on which prime ideals occur.
-/
noncomputable section
open NumberField DirectSymbol
open scoped Classical TensorProduct
namespace Goncharov

variable (F : Type) [Field F] [NumberField F]

private def logs (S : Finset (𝓞 F)) : Submodule ℝ (RealLog F) :=
  Submodule.span ℝ ((fun x : 𝓞 F => logValue (canonical F) (x : F)) '' (S : Set (𝓞 F)))

omit [NumberField F] in
private theorem logs_mono {S T : Finset (𝓞 F)} (h : S ⊆ T) : logs F S ≤ logs F T :=
  Submodule.span_mono (Set.image_mono (Finset.coe_subset.mpr h))

omit [NumberField F] in
private theorem logs_add {x y : RealLog F}
    (hx : ∃ S, x ∈ logs F S) (hy : ∃ T, y ∈ logs F T) :
    ∃ S, x+y ∈ logs F S := by
  obtain ⟨S,hS⟩ := hx
  obtain ⟨T,hT⟩ := hy
  exact ⟨S ∪ T, Submodule.add_mem _ (logs_mono F Finset.subset_union_left hS)
    (logs_mono F Finset.subset_union_right hT)⟩

private theorem logs_unit (u : Additive Fˣ) :
    ∃ S, canonical F u ∈ logs F S := by
  obtain ⟨x,y,_,he⟩ := IsFractionRing.div_surjective (A := 𝓞 F) (u.toMul.val)
  have hn : (x : F) / (y : F) ≠ 0 := he.trans_ne u.toMul.ne_zero
  have hx : (x : F) ≠ 0 := fun h => hn (by rw [h,zero_div])
  have hy : (y : F) ≠ 0 := fun h => hn (by rw [h,div_zero])
  have hu : canonical F u = logValue (canonical F) (u.toMul.val) := by
    rw [logValue,dif_pos u.toMul.ne_zero,
      show Units.mk0 u.toMul.val u.toMul.ne_zero = u.toMul from Units.ext rfl]
    rfl
  change (x : F) / (y : F) = u.toMul.val at he
  rw [hu,← he,log_div _ hx hy]
  exact ⟨{x,y},Submodule.sub_mem _ (Submodule.subset_span ⟨x,by simp,rfl⟩)
    (Submodule.subset_span ⟨y,by simp,rfl⟩)⟩

private theorem logs_one (v : RealLog F) : ∃ S, v ∈ logs F S := by
  induction v using TensorProduct.induction_on with
  | zero => exact ⟨∅,Submodule.zero_mem _⟩
  | add _ _ hx hy => exact logs_add F hx hy
  | tmul a b =>
    induction b using TensorProduct.induction_on with
    | zero => rw [TensorProduct.tmul_zero]; exact ⟨∅,Submodule.zero_mem _⟩
    | add _ _ hx hy => rw [TensorProduct.tmul_add]; exact logs_add F hx hy
    | tmul t u =>
      obtain ⟨S,hS⟩ := logs_unit F u
      refine ⟨S,?_⟩
      rw [TensorProduct.tmul_eq_smul_one_tmul t u,TensorProduct.tmul_smul,
        TensorProduct.tmul_eq_smul_one_tmul a]
      exact (logs F S).smul_of_tower_mem t ((logs F S).smul_mem a hS)

theorem finite_logs (q p : RealLog F) :
    ∃ S : Finset (𝓞 F),
      q ∈ Submodule.span ℝ ((fun x : 𝓞 F => logValue (canonical F) (x : F)) '' (S : Set (𝓞 F))) ∧
      p ∈ Submodule.span ℝ ((fun x : 𝓞 F => logValue (canonical F) (x : F)) '' (S : Set (𝓞 F))) := by
  obtain ⟨S,hS⟩ := logs_one F q
  obtain ⟨T,hT⟩ := logs_one F p
  exact ⟨S ∪ T, logs_mono F Finset.subset_union_left hS,
    logs_mono F Finset.subset_union_right hT⟩

end Goncharov
#print axioms Goncharov.finite_logs
