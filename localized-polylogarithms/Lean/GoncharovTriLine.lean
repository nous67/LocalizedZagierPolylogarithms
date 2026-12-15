import Mathlib

/-!
# Constancy on a real line with finitely many exceptional derivatives

Split the interval at each interior exceptional point. The mean value
theorem applies on the remaining intervals, including their endpoints
by continuity.
-/
open Set Filter
namespace GoncharovBW

private theorem const_interval {f : ℝ → ℝ} (hc : Continuous f)
    (S : Set ℝ) (hs : S.Finite) (a b : ℝ) (hab : a < b)
    (hd : ∀ t ∈ Ioo a b, t ∉ S → HasDerivAt f 0 t) : f a = f b := by
  induction S, hs using Set.Finite.induction_on generalizing a b with
  | empty =>
    obtain ⟨_,_,he⟩ := exists_hasDerivAt_eq_slope f (fun _ => 0) hab hc.continuousOn
      (fun t ht => hd t ht (notMem_empty t))
    exact (sub_eq_zero.mp ((div_eq_zero_iff.mp he.symm).resolve_right
      (sub_ne_zero.mpr hab.ne'))).symm
  | @insert c S _ _ ih =>
    by_cases h : c ∈ Ioo a b
    · refine (ih a c h.1 ?_).trans (ih c b h.2 ?_)
      · intro t ht hs
        exact hd t ⟨ht.1,ht.2.trans h.2⟩ (fun he => (mem_insert_iff.mp he).elim ht.2.ne hs)
      · intro t ht hs
        exact hd t ⟨h.1.trans ht.1,ht.2⟩ (fun he => (mem_insert_iff.mp he).elim ht.1.ne' hs)
    · refine ih a b hab ?_
      intro t ht hs
      exact hd t ht (fun he => (mem_insert_iff.mp he).elim (fun e => h (e ▸ ht)) hs)

theorem line_const {f : ℝ → ℝ} (hc : Continuous f)
    (hd : ∀ᶠ t in cofinite, HasDerivAt f 0 t) (a b : ℝ) : f a = f b := by
  let S := {t | ¬ HasDerivAt f 0 t}
  have hs : S.Finite := eventually_cofinite.mp hd
  have he (u v : ℝ) (huv : u < v) : f u = f v :=
    const_interval hc S hs u v huv (fun _ _ h => not_not.mp h)
  rcases lt_trichotomy a b with h|h|h
  · exact he a b h
  · exact congrArg f h
  · exact (he b a h).symm

end GoncharovBW
#print axioms GoncharovBW.line_const
