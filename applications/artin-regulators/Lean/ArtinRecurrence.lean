import ArtinHankel

/-!
Alternate orthogonality for the two moment forms. The even and odd
numerators are monic in w. At the last even step the leading power
lies in the earlier span, so the entire numerator vanishes.
-/
open Filter Module
open scoped Classical
noncomputable section
namespace ArtinRegulators.Squares
set_option maxHeartbeats 1500000
variable {F : Type} [Field F] [CharZero F]

namespace Moment
variable {g : Dual ℚ F} {w v A B : F} {k : ℕ}

theorem incl (w : F) (k : ℕ) : powers w k ≤ powers w (k+1) := by
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  exact power_mem w (Nat.lt_succ_of_lt i.isLt)

theorem shift_power {x : F} (hx : x ∈ powers w k) : w*x ∈ powers w (k+1) := by
  obtain ⟨c,rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).mp hx
  rw [Finset.mul_sum]
  apply Submodule.sum_mem
  intro i _
  rw [mul_smul_comm,← pow_succ']
  exact Submodule.smul_mem _ _ (power_mem _ (Nat.succ_lt_succ i.isLt))

structure Orth (g : Dual ℚ F) (w v : F) (k : ℕ) (A : F) : Prop where
  lead : A - w^k ∈ powers w k
  zero : ∀ i < k, g (v * (w^i * A)) = 0

theorem initial (g : Dual ℚ F) (w v : F) : Orth g w v 0 1 :=
  ⟨by simp,by simp⟩

theorem Orth.mem (h : Orth g w v k A) : A ∈ powers w (k+1) := by
  have he := (powers w (k+1)).add_mem (incl w k h.lead) (power_mem w (Nat.lt_succ_self k))
  simpa using he

theorem Orth.nonzero (h : Orth g w v k A) (hk : k < degree w)
    (hd : (gram g w v (k+1)).det ≠ 0) : g (v * (w^k * A)) ≠ 0 := by
  intro e
  have hA : A = 0 := by
    refine detect hd h.mem (fun i hi => ?_)
    rcases (Nat.lt_succ_iff.mp hi).eq_or_lt with rfl|h'
    · exact e
    · exact h.zero _ h'
  have hn := h.lead
  rw [hA,zero_sub,neg_mem_iff] at hn
  exact fresh hk hn

theorem Orth.close (h : Orth g w 1 k A) (hk : k = degree w) (hw : IsIntegral ℚ w)
    (hr : Regular g w) : A = 0 := by
  have hlast : w^k ∈ powers w k := hk ▸ last hw
  have hmem : A ∈ powers w k := by
    simpa using (powers w k).add_mem h.lead hlast
  have hd : (gram g w 1 k).det ≠ 0 := by
    cases k with
    | zero => simp
    | succ j => exact (hr j (by omega)).1
  exact detect hd hmem h.zero

theorem Orth.correct (h : Orth g w v k A) (hk : k < degree w)
    (hd : (gram g w v (k+1)).det ≠ 0) (hl : B - w^(k+1) ∈ powers w (k+1))
    (hz : ∀ i < k, g (v * (w^i * B)) = 0) (hn : g (v * (w^k * B)) ≠ 0) :
    ∃ c : ℚ, c ≠ 0 ∧ Orth g w v (k+1) (B + (c:F)*A) := by
  have ha := h.nonzero hk hd
  let c := -(g (v * (w^k * B))) / g (v * (w^k * A))
  refine ⟨c,div_ne_zero (neg_ne_zero.mpr hn) ha,?_,?_⟩
  · rw [add_sub_right_comm,← smul_eq_mul, Rat.cast_smul_eq_qsmul]
    exact (powers w (k+1)).add_mem hl (Submodule.smul_mem _ c h.mem)
  · intro i hi
    rw [← smul_eq_mul (c:F),Rat.cast_smul_eq_qsmul,mul_add,mul_add,
      mul_smul_comm,mul_smul_comm,map_add,map_smul,smul_eq_mul]
    rcases (Nat.lt_succ_iff.mp hi).eq_or_lt with rfl|h'
    · unfold c
      rw [div_mul_cancel₀ _ ha,add_neg_cancel]
    · rw [hz i h',h.zero i h',mul_zero,zero_add]

theorem advance_even (hr : Regular g w) (hk : k < degree w)
    (ha : Orth g w 1 k A) (hb : Orth g w w k B) :
    ∃ c : ℚ, c ≠ 0 ∧ Orth g w 1 (k+1) (w*B + (c:F)*A) := by
  apply ha.correct hk (hr k hk).1
  · rw [pow_succ',← mul_sub]
    exact shift_power hb.lead
  · intro i hi
    rw [one_mul,mul_left_comm]
    exact hb.zero i hi
  · rw [one_mul,mul_left_comm]
    exact hb.nonzero hk (hr k hk).2

theorem advance_odd (hr : Regular g w) (hk : k+1 < degree w)
    (hb : Orth g w w k B) (ha : Orth g w 1 (k+1) A) :
    ∃ c : ℚ, c ≠ 0 ∧ Orth g w w (k+1) (A + (c:F)*B) := by
  have h := Nat.lt_of_succ_lt hk
  apply hb.correct h (hr k h).2 ha.lead
  · intro i hi
    simpa only [one_mul,pow_succ',mul_assoc] using ha.zero (i+1) (Nat.succ_lt_succ hi)
  · simpa only [one_mul,pow_succ',mul_assoc] using ha.nonzero hk (hr _ hk).1

end Moment
end ArtinRegulators.Squares
#print axioms ArtinRegulators.Squares.Moment.Orth.close
#print axioms ArtinRegulators.Squares.Moment.advance_even
#print axioms ArtinRegulators.Squares.Moment.advance_odd
