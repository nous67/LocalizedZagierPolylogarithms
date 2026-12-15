import GoncharovPositive
import GoncharovSign

/-!
# Vanishing on the totally positive locus

A simultaneous upper comparison point for x and x² lets chamber rigidity
identify their values. Additivity then forces that value to vanish.
-/
namespace GoncharovDilogr
variable {F V I : Type} [Field F] [Infinite F] [Fintype I] [Nonempty I]
  [AddCommGroup V] [Module ℚ V] {f : F → V}

theorem FiveRelation.positive (h : FiveRelation f) (ρ : I → F →+* ℝ)
    (hz : ∀ x : F, (∀ i, 0 < ρ i x ∧ ρ i x < 1) → f x = 0)
    (x : F) (hx : ∀ i, 0 < ρ i x) (hx' : x ≠ 1) : f x = 0 := by
  obtain ⟨z,hz'⟩ := positive_aux ρ x hx hx'
  have hs : ∀ i, PairSide (ρ i x) (ρ i x) ∧ PairSide (ρ i x) (ρ i z) ∧
      PairSide (ρ i (x*x)) (ρ i z) := by
    intro i
    rw [map_mul]
    obtain ⟨hu,_,hs⟩ := hz' i
    have hn : ρ i x ≠ 1 := fun e => hx' ((ρ i).injective (e.trans (map_one _).symm))
    rcases hn.lt_or_gt with hl|hr
    · have hp := hx i
      have hq := hp.trans hu
      exact ⟨Or.inl ⟨hp,hl,hp,hl⟩,Or.inl ⟨hp,hl,hq,hs hl⟩,
        Or.inl ⟨mul_pos hp hp,by nlinarith,hq,hs hl⟩⟩
    · have hq := hr.trans hu
      exact ⟨Or.inr ⟨hr,hr⟩,Or.inr ⟨hr,hq⟩,Or.inr ⟨by nlinarith,hq⟩⟩
  have ha := h.same_eq ρ hz x z (fun i => (hs i).2.1) (fun i => (hz' i).1)
  have hb := h.same_eq ρ hz (x*x) z (fun i => (hs i).2.2)
    (fun i => by rw [map_mul,← sq]; exact (hz' i).2.1)
  rw [h.same_mul ρ hz x x (fun i => (hs i).1),← ha] at hb
  exact add_left_cancel (hb.trans (add_zero _).symm)

end GoncharovDilogr
#print axioms GoncharovDilogr.FiveRelation.positive
