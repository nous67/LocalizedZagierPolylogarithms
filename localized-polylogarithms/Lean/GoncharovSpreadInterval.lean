import GoncharovSymmetry

/-!
# Propagation of vanishing on rational arguments

The infimum of the left endpoints of symmetric open intervals of
vanishing still defines such an interval. If this endpoint were
positive, local extension there and reflection at one half would
enlarge the interval at both ends.
-/
namespace GoncharovDilogr

variable {V : Type} [AddCommGroup V] [Module ℚ V] {f : ℚ → V}

theorem FiveRelation.interval (h : FiveRelation f)
    (he : ∀ p : ℝ, 0 < p → p < 1/2 →
      (∀ q : ℚ, p < (q:ℝ) → (q:ℝ) < 1-p → f q = 0) →
      ∃ ε : ℝ, 0 < ε ∧ ∀ q : ℚ, p-ε < (q:ℝ) → (q:ℝ) < p+ε → f q = 0)
    (r : ℝ) (hr : 0 < r) (hz : ∀ q : ℚ, |(q:ℝ)-1/2| < r → f q = 0) :
    ∀ q : ℚ, 0 < q → q < 1 → f q = 0 := by
  let S : Set ℝ := {a | 0 ≤ a ∧ a < 1/2 ∧
    ∀ q : ℚ, a < (q:ℝ) → (q:ℝ) < 1-a → f q = 0}
  let a := max 0 (1/2-r)
  have ha : a < 1/2 := max_lt (by norm_num) (by linarith)
  have haS : a ∈ S := by
    refine ⟨le_max_left _ _,ha,?_⟩
    intro q hq hq'
    have hlo : 1/2-r ≤ a := le_max_right _ _
    exact hz q (abs_lt.mpr ⟨by linarith,by linarith⟩)
  have hs : S.Nonempty := ⟨a,haS⟩
  have hb : BddBelow S := ⟨0,fun _ hm => hm.1⟩
  let p := sInf S
  have hp : 0 ≤ p := le_csInf hs (fun _ hm => hm.1)
  have hp' : p < 1/2 := (csInf_le hb haS).trans_lt ha
  have hv : ∀ q : ℚ, p < (q:ℝ) → (q:ℝ) < 1-p → f q = 0 := by
    intro q hq hq'
    obtain ⟨b,hbS,hbq⟩ := exists_lt_of_csInf_lt hs
      (show p < min (q:ℝ) (1-q) from lt_min hq (by linarith))
    exact hbS.2.2 q (lt_min_iff.mp hbq).1 (by linarith [(lt_min_iff.mp hbq).2])
  have hp0 : p = 0 := by
    by_contra hne
    have hpos := lt_of_le_of_ne hp (Ne.symm hne)
    obtain ⟨ε,hε,hmore⟩ := he p hpos hp' hv
    let b := max 0 (p-ε)
    have hb0 : 0 ≤ b := le_max_left _ _
    have hbε : p-ε ≤ b := le_max_right _ _
    have hbp : b < p := max_lt hpos (by linarith)
    have hbS : b ∈ S := by
      refine ⟨hb0,hbp.trans hp',?_⟩
      intro q hq hq'
      by_cases hlo : (q:ℝ) ≤ p
      · exact hmore q (hbε.trans_lt hq) (by linarith)
      by_cases hhi : (q:ℝ) < 1-p
      · exact hv q (lt_of_not_ge hlo) hhi
      have hl : f (1-q) = 0 := by
        apply hmore
        · push_cast
          linarith
        · push_cast
          linarith
      have hq0 : (0:ℚ) < q := by exact_mod_cast (hb0.trans_lt hq)
      have hq1 : q < (1:ℚ) := by exact_mod_cast (show (q:ℝ) < 1 by linarith)
      rwa [h.reflect q hq0.ne' hq1.ne,neg_eq_zero] at hl
    exact (not_le_of_gt hbp) (csInf_le hb hbS)
  rw [hp0,sub_zero] at hv
  intro q hq hq'
  exact hv q (by exact_mod_cast hq) (by exact_mod_cast hq')

end GoncharovDilogr
#print axioms GoncharovDilogr.FiveRelation.interval
