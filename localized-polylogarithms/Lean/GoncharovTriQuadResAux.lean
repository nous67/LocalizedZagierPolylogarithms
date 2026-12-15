import GoncharovPolySpecialize

/-!
# Totalized residues of a cross-ratio

For a ratio of integral elements, a nonzero residue on either side suffices
for specialization. When three consecutive vertices coalesce the exceptional
cross-ratio differs from the exceptional ordinary ratio by a unit of residue one.
-/
noncomputable section
open GoncharovCut.Presentation.Spec
namespace GoncharovBW
variable {F : Type} [Field F] (t : F)
local notation "ρ" => res (finiteResidue t)
local notation "O" => finiteRing t

theorem resRatio {x y : RatFunc F} (hx : x ∈ O) (hy : y ∈ O)
    (h : ρ x ≠ 0 ∨ ρ y ≠ 0) : ρ (x/y) = ρ x / ρ y := by
  rcases h with hx' | hy'
  · rw [← inv_div,finite_res_inv,finiteResidue_div t hy hx hx',inv_div]
  · exact finiteResidue_div t hx hy hy'

theorem resDiff {x y : RatFunc F} (hx : x ∈ O) (hy : y ∈ O) :
    ρ (x-y) = ρ x - ρ y := by
  apply eq_sub_iff_add_eq.mpr
  rw [← res_add _ ((finiteRing t).toSubring.sub_mem hx hy) hy,sub_add_cancel]

theorem resQuadRatio {a b c : RatFunc F} (ha : a ∈ O) (hb : b ∈ O) (hc : c ∈ O)
    (h : ρ c ≠ ρ b ∨ ρ a ≠ ρ b) :
    ρ ((c-b)/(a-b)) = (ρ c-ρ b)/(ρ a-ρ b) := by
  rw [resRatio t ((finiteRing t).toSubring.sub_mem hc hb) ((finiteRing t).toSubring.sub_mem ha hb),
    resDiff t hc hb,resDiff t ha hb]
  simpa only [resDiff t hc hb,resDiff t ha hb,Ne,sub_eq_zero] using h

theorem resMulUnit (x : RatFunc F) {u : RatFunc F} (hu : u ∈ O) (h : ρ u = 1) :
    ρ (x*u) = ρ x := by
  by_cases hx : x ∈ O
  · rw [res_mul _ hx hu,h,mul_one]
  have hu' : ρ u ≠ 0 := h.symm ▸ one_ne_zero
  have hn : u ≠ 0 := by rintro rfl; simp at hu'
  have hxu : x*u ∉ O := by
    intro he
    have hi := (finiteRing_inverse_iff t hu hn).mpr hu'
    have hm := (finiteRing t).toSubring.mul_mem he hi
    rw [mul_inv_cancel_right₀ hn] at hm
    exact hx hm
  rw [res,dif_neg hxu,res,dif_neg hx]

theorem resQuadCollision {a b c d : RatFunc F}
    (ha : a ∈ O) (hc : c ∈ O) (hd : d ∈ O)
    (hac : ρ a = ρ c) (hcd : ρ c ≠ ρ d) :
    ρ (((d-a)*(c-b))/((b-a)*(c-d))) = ρ ((c-b)/(a-b)) := by
  have eh : ρ (d-c) ≠ 0 := by rw [resDiff t hd hc]; exact sub_ne_zero.mpr hcd.symm
  have hu := finiteRing_div t ((finiteRing t).toSubring.sub_mem hd ha) ((finiteRing t).toSubring.sub_mem hd hc) eh
  have hu' : ρ ((d-a)/(d-c)) = 1 := by
    rw [finiteResidue_div t ((finiteRing t).toSubring.sub_mem hd ha) ((finiteRing t).toSubring.sub_mem hd hc) eh,
      resDiff t hd ha,resDiff t hd hc,hac,div_self (sub_ne_zero.mpr hcd.symm)]
  rw [← resMulUnit t ((c-b)/(a-b)) hu hu',div_mul_div_comm,mul_comm (c-b) (d-a),
    show (a-b)*(d-c) = (b-a)*(c-d) by ring]

end GoncharovBW
#print axioms GoncharovBW.resQuadRatio
#print axioms GoncharovBW.resQuadCollision
