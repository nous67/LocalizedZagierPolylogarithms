import GoncharovTriQuadBasic
import GoncharovTriQuadResAux

/-!
# Specialization of the scalar expression on four vertices

If two opposite sides remain nonzero, every ratio specializes directly or
after inversion. Otherwise three consecutive vertices have the same residue.
In this case two potentially indeterminate terms cancel before specialization.
-/
noncomputable section
open GoncharovCut.Presentation.Spec
namespace GoncharovBW
set_option maxHeartbeats 1400000
variable {F : Type} [Field F] (t : F) (P : F → ℝ)
local notation "ρ" => res (finiteResidue t)
local notation "O" => finiteRing t

private def specializes (a b c d : RatFunc F) : Prop :=
  quadValue (fun z => P (ρ z)) a b c d = quadValue P (ρ a) (ρ b) (ρ c) (ρ d)

private theorem resApart {a b c d : RatFunc F}
    (ha : a ∈ O) (hb : b ∈ O) (hc : c ∈ O) (hd : d ∈ O)
    (hab : ρ a ≠ ρ b) (hcd : ρ c ≠ ρ d) :
    specializes t P a b c d := by
  have hn := (finiteRing t).toSubring.mul_mem
    ((finiteRing t).toSubring.sub_mem hd ha) ((finiteRing t).toSubring.sub_mem hc hb)
  have hm := (finiteRing t).toSubring.mul_mem
    ((finiteRing t).toSubring.sub_mem hb ha) ((finiteRing t).toSubring.sub_mem hc hd)
  have hu : ρ ((b-a)*(c-d)) ≠ 0 := by
    rw [res_mul _ ((finiteRing t).toSubring.sub_mem hb ha)
      ((finiteRing t).toSubring.sub_mem hc hd),resDiff t hb ha,resDiff t hc hd]
    exact mul_ne_zero (sub_ne_zero.mpr hab.symm) (sub_ne_zero.mpr hcd)
  simp only [specializes,quadValue]
  rw [resQuadRatio t ha hb hc (.inr hab),resQuadRatio t hb hc hd (.inl hcd.symm),
    resQuadRatio t hc hd ha (.inr hcd),resQuadRatio t hd ha hb (.inl hab.symm),
    finiteResidue_div t hn hm hu,
    res_mul _ ((finiteRing t).toSubring.sub_mem hd ha) ((finiteRing t).toSubring.sub_mem hc hb),
    res_mul _ ((finiteRing t).toSubring.sub_mem hb ha) ((finiteRing t).toSubring.sub_mem hc hd),
    resDiff t hd ha,resDiff t hc hb,resDiff t hb ha,resDiff t hc hd,res_one]

private theorem resCollision (h0 : P 0 = 0) {a b c d : RatFunc F}
    (ha : a ∈ O) (hb : b ∈ O) (hc : c ∈ O) (hd : d ∈ O)
    (hab : ρ a = ρ b) (hbc : ρ b = ρ c) (hcd : ρ c ≠ ρ d) :
    specializes t P a b c d := by
  have hac := hab.trans hbc
  have hda : ρ d ≠ ρ a := by rw [hac]; exact hcd.symm
  simp only [specializes,quadValue]
  rw [resQuadRatio t hb hc hd (.inl hcd.symm),resQuadRatio t hc hd ha (.inr hcd),
    resQuadRatio t hd ha hb (.inr hda),
    resQuadCollision t ha hc hd hac hcd,res_one]
  simp only [hab,hbc,sub_self,zero_mul,mul_zero,div_zero,zero_div,h0]
  ring

theorem quadValue_res (h0 : P 0 = 0) (hi : ∀ x : F, P x⁻¹ = P x)
    (a b c d : RatFunc F) (ha : a ∈ O) (hb : b ∈ O) (hc : c ∈ O) (hd : d ∈ O)
    (hne : ¬ (ρ a = ρ b ∧ ρ b = ρ c ∧ ρ c = ρ d)) :
    quadValue (fun z => P (ρ z)) a b c d = quadValue P (ρ a) (ρ b) (ρ c) (ρ d) := by
  have rot (x y z w : RatFunc F) : specializes t P y z w x → specializes t P x y z w := by
    have hj (u : RatFunc F) : P (ρ u⁻¹) = P (ρ u) := by rw [finite_res_inv,hi]
    unfold specializes
    rw [quadValue_rotate _ hj,quadValue_rotate P hi]
    exact id
  by_cases hab : ρ a = ρ b
  · by_cases hbc : ρ b = ρ c
    · exact resCollision t P h0 ha hb hc hd hab hbc (fun hcd => hne ⟨hab,hbc,hcd⟩)
    by_cases hda : ρ d = ρ a
    · exact rot a b c d (rot b c d a (rot c d a b
        (resCollision t P h0 hd ha hb hc hda hab hbc)))
    exact rot a b c d (resApart t P hb hc hd ha hbc hda)
  by_cases hcd : ρ c = ρ d
  · by_cases hda : ρ d = ρ a
    · exact rot a b c d (rot b c d a (resCollision t P h0 hc hd ha hb hcd hda hab))
    by_cases hbc : ρ b = ρ c
    · exact rot a b c d (resCollision t P h0 hb hc hd ha hbc hcd hda)
    exact rot a b c d (resApart t P hb hc hd ha hbc hda)
  exact resApart t P ha hb hc hd hab hcd

end GoncharovBW
#print axioms GoncharovBW.quadValue_res
