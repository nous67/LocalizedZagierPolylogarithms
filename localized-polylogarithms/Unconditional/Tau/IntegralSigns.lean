import PositiveCore
import Window
import TauCeti.RingTheory.BlochGroup.InversionSymbol

/-!
# Integral propagation across real sign chambers

In the five-term equation at x,y put r = y/x, s = (1-x)/(1-y).
Combining the two chamber products leaves precisely the error
g(rs) - g(r) - g(s), where g(t) = f(t) + f(1/t). It vanishes by
multiplicativity into the additive group. This saves one factor of two
compared with clearing the inversion defects first.

The real inequalities and the simultaneous comparison point are from
GoncharovPositive and GoncharovSign in the main repository.
-/
noncomputable section
namespace ZagierBridge.Signs
open TauCeti GoncharovDilogr NumberField Filter
open scoped Classical
set_option maxHeartbeats 2000000

section
variable {F V I : Type} [Field F] [AddCommGroup V] [Nonempty I] {f : F → V}
    (hf : FiveRelation f)
    (hg : ∀ r s, r ≠ 0 → s ≠ 0 →
      f (r*s) + f (r*s)⁻¹ = (f r + f r⁻¹) + (f s + f s⁻¹))
    (ρ : I → F →+* ℝ)
    (hz : ∀ x : F, (∀ i, 0 < ρ i x ∧ ρ i x < 1) → f x = 0)
include hf hg hz

theorem twice_eq (x y : F) (hxy : SameSide ρ x y) (hlt : ∀ i, ρ i x < ρ i y) :
    (2:ℕ) • f x = (2:ℕ) • f y := by
  let r := y/x
  let s := (1-x)/(1-y)
  have hu : ∀ i, 1 < ρ i r ∧ PairSide (ρ i x) (ρ i s⁻¹) ∧
      PairSide (ρ i y) (ρ i (r*s)⁻¹) := by
    intro i
    simpa only [r,s,map_div₀,map_sub,map_one,map_inv₀,map_mul] using (hxy i).ratios (hlt i)
  obtain ⟨hx,hx'⟩ := regular ρ x (fun i => (hxy i).facts.1)
  obtain ⟨hy,hy'⟩ := regular ρ y (fun i => (hxy i).facts.2)
  have hne : x ≠ y := by
    obtain ⟨i⟩ := ‹Nonempty I›
    exact fun e => (hlt i).ne (congrArg (ρ i) e)
  have hr : r ≠ 0 := div_ne_zero hy hx
  have hs : s ≠ 0 := div_ne_zero (sub_ne_zero.mpr hx'.symm) (sub_ne_zero.mpr hy'.symm)
  have ha := hf.same_mul ρ hz x s⁻¹ (fun i => (hu i).2.1)
  have hb := hf.same_mul ρ hz y (r*s)⁻¹ (fun i => (hu i).2.2)
  have he : y * (r*s)⁻¹ = x * s⁻¹ := by
    rw [mul_inv,← mul_assoc,show y * r⁻¹ = x by unfold r; field_simp]
  rw [he,ha] at hb
  have hd := hg r s hr hs
  rw [hz r⁻¹ (fun i => by rw [map_inv₀]; exact ⟨inv_pos.mpr (zero_lt_one.trans (hu i).1), inv_lt_one_of_one_lt₀ (hu i).1⟩),add_zero] at hd
  have e : f x - f y + f r - f (r*s) + f s = 0 := hf x y hx hx' hy hy' hne
  rw [two_smul,two_smul,← sub_eq_zero]
  calc
    _ = (f x - f y + f r - f (r*s) + f s) +
        ((f x + f s⁻¹) - (f y + f (r*s)⁻¹)) +
        ((f (r*s) + f (r*s)⁻¹) - (f r + (f s + f s⁻¹))) := by abel
    _ = 0 := by rw [e,hb,hd,sub_self,sub_self,add_zero,add_zero]

theorem twice_positive [Fintype I] (x : F) (hx : ∀ i, 0 < ρ i x) (hx' : x ≠ 1) :
    (2:ℕ) • f x = 0 := by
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
  have ha := twice_eq hf hg ρ hz x z (fun i => (hs i).2.1) (fun i => (hz' i).1)
  have hb := twice_eq hf hg ρ hz (x*x) z (fun i => (hs i).2.2)
    (fun i => by rw [map_mul,← sq]; exact (hz' i).2.1)
  rw [hf.same_mul ρ hz x x (fun i => (hs i).1),smul_add,← ha] at hb
  exact add_left_cancel (hb.trans (add_zero _).symm)

end
end ZagierBridge.Signs
#print axioms ZagierBridge.Signs.twice_positive
