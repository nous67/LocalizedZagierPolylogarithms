import GoncharovSymmetry

/-!
# Five-term rigidity on positive chambers

Products within a chamber are additive for any solution that vanishes on
the open unit cube. At two strictly ordered points of the same chamber,
the five-term comparison gives the opposite sign to the product comparison.
-/
namespace GoncharovDilogr
set_option maxHeartbeats 1000000

def PairSide (x y : ℝ) : Prop :=
  (0 < x ∧ x < 1 ∧ 0 < y ∧ y < 1) ∨ (1 < x ∧ 1 < y)

namespace PairSide
variable {x y : ℝ}

theorem facts (h : PairSide x y) : (0 < x ∧ x ≠ 1) ∧ (0 < y ∧ y ≠ 1) := by
  rcases h with ⟨hx,hx',hy,hy'⟩ | ⟨hx,hy⟩
  · exact ⟨⟨hx,hx'.ne⟩,hy,hy'.ne⟩
  · exact ⟨⟨by linarith,hx.ne'⟩,by linarith,hy.ne'⟩

theorem unit (h : PairSide x y) :
    let a := (y-1)/(x*y-1)
    (0 < a ∧ a < 1) ∧ (0 < x*a ∧ x*a < 1) := by
  dsimp only
  rcases h with ⟨hx,hx',hy,hy'⟩ | ⟨hx,hy⟩
  · have hd : x*y-1 < 0 := by nlinarith
    have ha := div_pos_of_neg_of_neg (sub_neg.mpr hy') hd
    refine ⟨⟨ha,(div_lt_iff_of_neg hd).mpr (by nlinarith)⟩,mul_pos hx ha,?_⟩
    rw [← mul_div_assoc,div_lt_iff_of_neg hd]
    nlinarith
  · have hd : 0 < x*y-1 := by nlinarith
    have ha := div_pos (sub_pos.mpr hy) hd
    refine ⟨⟨ha,(div_lt_iff₀ hd).mpr (by nlinarith)⟩,mul_pos (by linarith) ha,?_⟩
    rw [← mul_div_assoc,div_lt_iff₀ hd]
    nlinarith

private theorem inverse_small {a : ℝ} (ha : 1 < a) : 0 < a⁻¹ ∧ a⁻¹ < 1 := by
  have hp : 0 < a := by linarith
  exact ⟨inv_pos.mpr hp,by rw [← one_div,div_lt_iff₀ hp,one_mul]; exact ha⟩

private theorem inverse_large {a : ℝ} (hp : 0 < a) (ha : a < 1) : 1 < a⁻¹ := by
  rw [← one_div,one_lt_div hp]
  exact ha

theorem ratios (h : PairSide x y) (hlt : x < y) :
    let s := (1-x)/(1-y)
    let r := y/x
    1 < r ∧ PairSide x s⁻¹ ∧ PairSide y (r*s)⁻¹ := by
  have hx0 := h.facts.1.1
  have hr := (one_lt_div hx0).mpr hlt
  dsimp only
  refine ⟨hr,?_⟩
  rcases h with ⟨hx,hx',hy,hy'⟩ | ⟨hx,hy⟩
  · have hs := (one_lt_div (sub_pos.mpr hy')).mpr (show 1-y < 1-x by linarith)
    have ht : 1 < y/x * ((1-x)/(1-y)) := by nlinarith
    exact ⟨Or.inl ⟨hx,hx',inverse_small hs⟩,Or.inl ⟨hy,hy',inverse_small ht⟩⟩
  · have hs := div_pos_of_neg_of_neg (sub_neg.mpr hx) (sub_neg.mpr hy)
    have hs' : (1-x)/(1-y) < 1 := (div_lt_one_of_neg (sub_neg.mpr hy)).mpr (by linarith)
    have ht : y/x * ((1-x)/(1-y)) < 1 := by
      rw [div_mul_eq_mul_div,div_lt_iff₀ hx0,← mul_div_assoc,div_lt_iff_of_neg (sub_neg.mpr hy)]
      nlinarith
    exact ⟨Or.inr ⟨hx,inverse_large hs hs'⟩,
      Or.inr ⟨hy,inverse_large (mul_pos (by linarith) hs) ht⟩⟩

end PairSide

variable {F I V : Type} [Field F] [AddCommGroup V] [Module ℚ V]

def SameSide (ρ : I → F →+* ℝ) (x y : F) : Prop := ∀ i, PairSide (ρ i x) (ρ i y)

variable [Nonempty I]

private theorem regular (ρ : I → F →+* ℝ) (x : F)
    (h : ∀ i, 0 < ρ i x ∧ ρ i x ≠ 1) : x ≠ 0 ∧ x ≠ 1 := by
  obtain ⟨i⟩ := ‹Nonempty I›
  exact ⟨fun e => (h i).1.ne' (by rw [e,map_zero]),fun e => (h i).2 (by rw [e,map_one])⟩

namespace FiveRelation
variable {f : F → V} (h : FiveRelation f) (ρ : I → F →+* ℝ)
  (hz : ∀ x : F, (∀ i, 0 < ρ i x ∧ ρ i x < 1) → f x = 0)
include h hz

omit [Module ℚ V] in
theorem same_mul (x y : F) (hxy : SameSide ρ x y) : f (x*y) = f x + f y := by
  let a := (y-1)/(x*y-1)
  let b := x*a
  have hu : ∀ i, (0 < ρ i a ∧ ρ i a < 1) ∧ (0 < ρ i b ∧ ρ i b < 1) := by
    intro i
    simpa only [b,a,map_div₀,map_sub,map_one,map_mul] using (hxy i).unit
  obtain ⟨ha,ha'⟩ := regular ρ a (fun i => ⟨(hu i).1.1,(hu i).1.2.ne⟩)
  obtain ⟨hb,hb'⟩ := regular ρ b (fun i => ⟨(hu i).2.1,(hu i).2.2.ne⟩)
  have hx' := (regular ρ x fun i => (hxy i).facts.1).2
  have hab : a ≠ b := fun e => hx' (mul_right_cancel₀ ha (e.symm.trans (one_mul a).symm))
  have hd : x*y-1 ≠ 0 := fun e => ha (by unfold a; rw [e,div_zero])
  have hr : b/a = x := mul_div_cancel_right₀ x ha
  have hs : (1-a)/(1-b) = y := by
    apply (div_eq_iff (sub_ne_zero.mpr hb'.symm)).mpr
    have hk : a * (x*y-1) = y-1 := div_mul_cancel₀ _ hd
    unfold b
    linear_combination hk
  have ht := h a b ha ha' hb hb' hab
  rw [hz a (fun i => (hu i).1),hz b (fun i => (hu i).2),hr,hs] at ht
  calc
    _ = (f x + f y) - (0-0+f x-f (x*y)+f y) := by abel
    _ = _ := by rw [ht,sub_zero]

variable [Infinite F]

theorem same_eq (x y : F) (hxy : SameSide ρ x y) (hlt : ∀ i, ρ i x < ρ i y) :
    f x = f y := by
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
  obtain ⟨hr,hr'⟩ := regular ρ r (fun i => ⟨zero_lt_one.trans (hu i).1,(hu i).1.ne'⟩)
  obtain ⟨hs,hs'⟩ := regular ρ s⁻¹ (fun i => (hu i).2.1.facts.2)
  obtain ⟨ht,ht'⟩ := regular ρ (r*s)⁻¹ (fun i => (hu i).2.2.facts.2)
  have hz' : f r = 0 := by
    have ha := hz r⁻¹ (fun i => by rw [map_inv₀]; exact PairSide.inverse_small (hu i).1)
    rw [h.inv r hr hr',neg_eq_zero] at ha
    exact ha
  have he : y * (r*s)⁻¹ = x * s⁻¹ := by
    rw [mul_inv,← mul_assoc,show y * r⁻¹ = x by unfold r; field_simp]
  have ha := h.same_mul ρ hz x s⁻¹ (fun i => (hu i).2.1)
  have hb := h.same_mul ρ hz y (r*s)⁻¹ (fun i => (hu i).2.2)
  rw [he,ha,h.inv s (by simpa using hs) (inv_ne_one.mp hs'),
    h.inv (r*s) (by simpa only [ne_eq,inv_eq_zero] using ht) (inv_ne_one.mp ht')] at hb
  have hf : f x - f y + f r - f (r*s) + f s = 0 := h x y hx hx' hy hy' hne
  rw [hz'] at hf
  have hd : (2:ℚ) • (f x - f y) = 0 := by
    rw [two_smul]
    calc
      _ = (f x - f y + 0 - f (r*s) + f s) +
          ((f x + -f s) - (f y + -f (r*s))) := by abel
      _ = 0 := by rw [hf,hb,sub_self,add_zero]
  exact sub_eq_zero.mp ((smul_eq_zero.mp hd).resolve_left (by norm_num))

end FiveRelation
end GoncharovDilogr
#print axioms GoncharovDilogr.FiveRelation.same_mul
#print axioms GoncharovDilogr.FiveRelation.same_eq
