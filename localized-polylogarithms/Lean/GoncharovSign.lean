import GoncharovSymmetry

/-!
# A simultaneous upper point for finitely many real embeddings

At coordinates below one, high powers become small enough to keep
the midpoint correction below one. At all remaining coordinates,
powers of exponent at least two dominate the square.
-/
namespace GoncharovDilogr
open Filter

variable {F I : Type} [Field F] [Fintype I]

theorem positive_aux (ρ : I → F →+* ℝ) (x : F)
    (hx : ∀ i, 0 < ρ i x) (_h1 : x ≠ 1) :
    ∃ z : F, ∀ i, ρ i x < ρ i z ∧ (ρ i x)^2 < ρ i z ∧
      (ρ i x < 1 → ρ i z < 1) := by
  have small : ∀ᶠ k : ℕ in atTop, ∀ i, ρ i x < 1 → (ρ i x)^k < (1-ρ i x)/2 := by
    apply eventually_all.mpr
    intro i
    by_cases h : ρ i x < 1
    · have ht := tendsto_pow_atTop_nhds_zero_of_lt_one (hx i).le h
      exact (ht.eventually (gt_mem_nhds (show (0:ℝ) < (1-ρ i x)/2 by linarith))).mono
        (fun _ hk _ => hk)
    · exact Eventually.of_forall fun _ hi => False.elim (h hi)
  obtain ⟨k,hk,hs⟩ := ((eventually_ge_atTop (2:ℕ)).and small).exists
  refine ⟨x^k + (1+x)/2,fun i => ?_⟩
  rw [map_add,map_pow,map_div₀,map_add,map_one,map_ofNat]
  rcases lt_or_ge (ρ i x) 1 with hl|hu
  · have hpow := pow_pos (hx i) k
    have hx2 : (ρ i x)^2 < ρ i x := by nlinarith [hx i]
    exact ⟨by linarith,by linarith,fun _ => by linarith [hs i hl]⟩
  · have hpow := pow_le_pow_right₀ hu hk
    have hx2 : ρ i x ≤ (ρ i x)^2 := by nlinarith
    exact ⟨by linarith,by linarith,fun h => False.elim (hu.not_gt h)⟩

end GoncharovDilogr
#print axioms GoncharovDilogr.positive_aux
